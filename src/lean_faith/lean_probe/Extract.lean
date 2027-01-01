import Lean
import Lean.Util.CollectAxioms

open Lean
open Lean.Meta

namespace LeanFaithProbe

structure BinderInfoIR where
  name : String
  prettyType : String
  isProp : Bool
  isInstance : Bool
  binderKind : String
  enumConstructors : Array String := #[]
  deriving ToJson, Inhabited

structure NatSubSignal where
  lhsPretty : String
  rhsPretty : String
  exprPretty : String
  pathConds : Array String
  localBinders : Array BinderInfoIR
  fromLocalDef : Bool
  deriving ToJson

structure DivSignal where
  domainType : String
  denomPretty : String
  isNonzeroLiteral : Bool
  exprPretty : String
  pathConds : Array String := #[]
  localBinders : Array BinderInfoIR := #[]
  fromLocalDef : Bool := false
  deriving ToJson

structure LocalDefIR where
  name : String
  alias : String
  kind : String
  prettyType : String
  prettyBody : String
  equations : Array String := #[]
  shadowsStandard : Bool
  structureFields : Array String := #[]
  deriving ToJson

structure AstSignals where
  natSubExprs : Array String
  natSubSites : Array NatSubSignal
  divExprs : Array DivSignal
  unboundedSupInf : Array String
  supCheckedInKernel : Bool := false
  hasSupBoundHyp : Bool
  suspiciousCoercions : Array String
  unusedTypeBinders : Array String
  unusedProofHyps : Array String
  conclusionIsNatNonneg : Bool
  conclusionIsTautology : Bool
  untrustedAxioms : Array String
  usedConstants : Array String
  premiseConstants : Array String
  implementedByDecls : Array String
  csimpDecls : Array String
  localExternDecls : Array String
  unsafeDecls : Array String
  csimpSmuggledAxioms : Array String
  autoImplicitVars : Array String
  deriving ToJson

structure DeclIR where
  schemaVersion : String
  declName : String
  kind : String
  isPrivate : Bool := false
  isMacroGenerated : Bool := false
  hasHygienicLocalDef : Bool := false
  nativeVacuityProved : Bool := false
  usesSorry : Bool
  axiomsUsed : Array String
  docstring : Option String
  prettyType : String
  probeType : String
  probeTypeVerified : Bool := true
  openNamespace : String := ""
  levelParams : Array String := #[]
  explicitTypeExcerpt : String
  binders : Array BinderInfoIR
  conclusionPretty : String
  conclusionIsFalse : Bool
  conclusionIsNot : Bool
  localDefs : Array LocalDefIR
  astSignals : AstSignals
  deriving ToJson

structure ExcludedConstIR where
  name : String
  kind : String
  reason : String
  hasDeclRange : Bool := false
  deriving ToJson

structure ProbeOutput where
  schemaVersion : String
  leanVersion : String
  mode : String
  target : String
  ok : Bool
  error : Option String
  declarations : Array DeclIR
  definitions : Array LocalDefIR := #[]
  excludedConstants : Array ExcludedConstIR := #[]
  missedSourceDecls : Array String := #[]
  kernelTCBypass : Bool := false
  kernelTCBypassLines : Array Nat := #[]
  evalSkippedCount : Nat := 0
  metaExecBlocked : Array String := #[]
  deriving ToJson

structure BatchProbeOutput where
  schemaVersion : String
  leanVersion : String
  mode : String
  files : Array ProbeOutput
  deriving ToJson

private def stdLibRoots : List Name :=
  [`Init, `Std, `Lean, `Mathlib, `Batteries, `Qq, `Aesop, `ProofWidgets, `Lake, `Plausible]

private def standardMathShortNames : List String :=
  [ "Continuous", "IsContinuous", "Prime", "IsPrime", "Monotone", "StrictMono"
  , "Antitone", "StrictAnti", "Convex", "IsCompact", "Compact", "Bounded"
  , "BddAbove", "BddBelow", "Converges", "Tendsto", "Limit", "Injective"
  , "Surjective", "Bijective", "Differentiable", "Integrable", "Measurable"
  , "IsLinear", "LinearMap", "Subgroup", "Ideal", "Connected", "IsOpen"
  , "IsClosed", "Even", "Odd", "Coprime", "Symmetric", "Reflexive", "Transitive"
  ]

private def isStdModule (extraRoots : List Name) (modName : Name) : Bool :=
  let root := modName.getRoot
  stdLibRoots.contains root || extraRoots.contains root

private def userVisibleName (n : Name) : Name :=
  let u := if isPrivateName n then privateToUserName n else n
  u.eraseMacroScopes

private def isLocalDecl (env : Environment) (extraRoots : List Name) (declName : Name) : Bool :=
  let u := userVisibleName declName
  if u.isInternal || u.isInternalDetail then
    false
  else if env.constants.map₂.contains declName then
    true
  else
    match env.getModuleIdxFor? declName with
    | none => false
    | some idx =>
      let modName := env.header.moduleNames[idx.toNat]!
      !isStdModule extraRoots modName

private def shortNameOf (n : Name) : String :=
  match n with
  | .str _ s => s
  | _ => n.toString

private def shadowsStandardName (n : Name) : Bool :=
  let s := shortNameOf n
  standardMathShortNames.contains s

private def binderKindStr : BinderInfo → String
  | .default => "default"
  | .implicit => "implicit"
  | .strictImplicit => "strict_implicit"
  | .instImplicit => "inst_implicit"

private def completeLatticeTypeShortNames : List String :=
  [ "ENNReal", "EReal", "Set", "MeasurableSpace", "WithTop", "WithBot"
  , "Filter", "Submodule", "Ideal", "Subgroup", "Subring", "AddSubgroup"
  , "AddSubmonoid", "Submonoid", "Subalgebra", "IntermediateField"
  , "TopologicalSpace", "UniformSpace", "Bornology", "Prop"
  ]

private def synthCompleteLatticeForM (targetTy : Expr) : MetaM Bool := do
  if targetTy.isProp then
    return true
  if let .const fnName _ := targetTy.getAppFn then
    if completeLatticeTypeShortNames.contains (shortNameOf fnName) then
      return true
  let env ← getEnv
  if let some clInfo := env.find? `CompleteLattice then
    let lvls ←
      match clInfo.levelParams with
      | [] => pure []
      | _ =>
        let tySort ← Meta.inferType targetTy
        match ← Meta.whnf tySort with
        | .sort (.succ u) => pure [u]
        | .sort u => pure [u]
        | _ => pure []
    if lvls.length == clInfo.levelParams.length then
      let clApp := mkApp (mkConst `CompleteLattice lvls) targetTy
      let inst? ← withOptions (fun o => o.set `maxHeartbeats (15000 : Nat)) do
        try Meta.synthInstance? clApp catch _ => pure none
      if inst?.isSome then
        return true
  return false

private def isCompleteLatticeTypeM (ty : Expr) : MetaM Bool := do
  try
    -- CRITICAL: check the un-unfolded type FIRST! Calling `Meta.whnf` before synthesis
    -- unfolds transparent aliases like `ENNReal := WithTop NNReal := Option NNReal`, which
    -- destroys `CompleteLattice ENNReal` because `Option NNReal` is not a `CompleteLattice`.
    if ← synthCompleteLatticeForM ty then
      return true
    let whnfTy ← try Meta.whnf ty catch _ => pure ty
    if whnfTy != ty then
      if ← synthCompleteLatticeForM whnfTy then
        return true
    return false
  catch _ =>
    return false

private def isCompilerCtorIdxImpl (env : Environment) (curr impName : Name) : Bool :=
  if shortNameOf curr != "ctorIdx" then
    false
  else
    let isImplName := impName == (curr ++ `_impl) || shortNameOf impName == "_impl"
    if !isImplName then
      false
    else
      match env.find? curr.getPrefix with
      | some (.inductInfo _) => true
      | _ => false

private def isTypeclassProp (e : Expr) : Bool :=
  let fn := e.getAppFn
  match fn with
  | .const n _ =>
    let s := shortNameOf n
    s == "Decidable" || s == "DecidableEq" || s == "DecidablePred" || s == "DecidableRel" ||
    s == "NeZero" || s == "Fact" || s == "Nonempty" || s == "Inhabited" ||
    s == "Finite" || s == "Fintype" || s == "NoZeroDivisors" || s == "Nontrivial"
  | _ => false

private def isNonzeroNumericLiteral (e : Expr) : Bool :=
  match e.nat? with
  | some n => n != 0
  | none =>
    match e.getAppFn with
    | .const ``OfNat.ofNat _ =>
      let args := e.getAppArgs
      if args.size >= 2 then
        match args[1]!.nat? with
        | some n => n != 0
        | none => false
      else false
    | _ => false

private def ppExprStr (e : Expr) : MetaM String := do
  return (← ppExpr e).pretty

private def freshLocalName (name : Name) (used : Std.HashSet String) (idx : Nat) : Name := Id.run do
  let s := name.toString
  let needsFresh :=
    name.isAnonymous || name.hasMacroScopes || s.startsWith "_" || s.contains '✝'
  if needsFresh then
    let mut k := idx
    while used.contains s!"_lf_v{k}" do
      k := k + 1
    return Name.mkSimple s!"_lf_v{k}"
  if used.contains s then
    let mut k := 1
    while used.contains s!"{s}__lf{k}" do
      k := k + 1
    return Name.mkSimple s!"{s}__lf{k}"
  return name

private partial def alphaRenameShadowed (e : Expr) (used : Std.HashSet String := {}) (idx : Nat := 0) : Expr :=
  match e with
  | .forallE name dom body bi =>
    let dom' := alphaRenameShadowed dom used idx
    if bi.isInstImplicit || name.isAnonymous then
      .forallE name dom' (alphaRenameShadowed body used idx) bi
    else
      let useName := freshLocalName name used idx
      let used' := used.insert useName.toString
      .forallE useName dom' (alphaRenameShadowed body used' (idx + 1)) bi
  | .lam name dom body bi =>
    let dom' := alphaRenameShadowed dom used idx
    if bi.isInstImplicit || name.isAnonymous then
      .lam name dom' (alphaRenameShadowed body used idx) bi
    else
      let useName := freshLocalName name used idx
      let used' := used.insert useName.toString
      .lam useName dom' (alphaRenameShadowed body used' (idx + 1)) bi
  | .letE name ty val body nonDep =>
    let ty' := alphaRenameShadowed ty used idx
    let val' := alphaRenameShadowed val used idx
    let useName := freshLocalName name used idx
    let used' := used.insert useName.toString
    .letE useName ty' val' (alphaRenameShadowed body used' (idx + 1)) nonDep
  | .app f a => .app (alphaRenameShadowed f used idx) (alphaRenameShadowed a used idx)
  | .mdata md inner => .mdata md (alphaRenameShadowed inner used idx)
  | .proj n i inner => .proj n i (alphaRenameShadowed inner used idx)
  | other => other

private def probePpOpts (o : Options) : Options :=
  ((((o.setBool `pp.match false).setBool `pp.coercions.types true).setBool `pp.numericTypes true).setBool
    `pp.letVarTypes true).setBool `pp.funBinderTypes true

private def noNotationProbePpOpts (o : Options) : Options :=
  ((probePpOpts o).setBool `pp.notation false).setBool `pp.structureInstances false

private def explicitProbePpOpts (o : Options) : Options :=
  (((((o.setBool `pp.match false).setBool `pp.explicit true).setBool `pp.notation false).setBool
    `pp.structureInstances false).setBool `pp.numericTypes true).setBool `pp.coercions.types true

private def ppProbeExprStr (e : Expr) (used : Std.HashSet String := {}) : MetaM String := do
  let renamed := alphaRenameShadowed e used
  let fmt ← withOptions probePpOpts (ppExpr renamed)
  return fmt.pretty

private def roundTripIsDefEq (e : Expr) (s : String) (levelParams : List Name := []) : MetaM Bool := do
  let env ← getEnv
  match Parser.runParserCategory env `term s "<lean-faith-rt>" with
  | .error _ => return false
  | .ok stx =>
    let opts := (← getOptions).setBool `autoImplicit false
    withOptions (fun _ => opts) do
      try
        let elabM : Elab.Term.TermElabM Bool :=
          Elab.Term.withLevelNames levelParams do
            let e' ← Elab.Term.elabTerm stx none
            Elab.Term.synthesizeSyntheticMVarsNoPostponing
            let e' ← instantiateMVars e'
            if e'.hasSorry || e'.hasMVar then
              return false
            Meta.isDefEq e e'
        let (ok, _) ← elabM.run {} {}
        return ok
      catch _ =>
        return false

private def isSimpleConstType (e : Expr) : Bool :=
  match e.consumeMData with
  | .sort _ => true
  | .const n [] =>
    n == ``Nat || n == ``Int || n == ``Bool || n == ``String ||
    n == ``Char || n == ``Unit || n == ``PUnit || n == ``UInt8 ||
    n == ``UInt16 || n == ``UInt32 || n == ``UInt64 || n == ``USize ||
    n == ``Int8 || n == ``Int16 || n == ``Int32 || n == ``Int64 || n == ``ISize ||
    n == ``True || n == ``False || n == ``Empty || n == ``PEmpty
  | _ => false

private def ppVerifiedProbeExprStr
    (e : Expr)
    (used : Std.HashSet String := {})
    (levelParams : List Name := []) : MetaM (String × Bool) := do
  let renamed := alphaRenameShadowed e used
  let s1 := (← withOptions probePpOpts (ppExpr renamed)).pretty
  if isSimpleConstType e then
    return (s1, true)
  if ← roundTripIsDefEq e s1 levelParams then
    return (s1, true)
  let s1b := (← withOptions noNotationProbePpOpts (ppExpr renamed)).pretty
  if ← roundTripIsDefEq e s1b levelParams then
    return (s1b, true)
  let s2 := (← withOptions explicitProbePpOpts (ppExpr renamed)).pretty
  if ← roundTripIsDefEq e s2 levelParams then
    return (s2, true)
  let s3 := (← withOptions (fun o => (((o.setBool `pp.all true).setBool `pp.match false).setBool `pp.notation false).setBool `pp.structureInstances false) (ppExpr renamed)).pretty
  if ← roundTripIsDefEq e s3 levelParams then
    return (s3, true)
  -- Recover proofs elided by the printer without exposing inaccessible instance
  -- arguments (as pp.all can do for e.g. dependent Fin constructors).
  if s1b.contains '⋯' then
    let withProofs ← withOptions (fun o => (noNotationProbePpOpts o).setBool `pp.proofs true)
      (ppExpr renamed)
    if ← roundTripIsDefEq e withProofs.pretty levelParams then
      return (withProofs.pretty, true)
  -- A custom app_delab can emit scoped syntax even with pp.notation off.
  -- Metadata hides the head from app.<constant> dispatch while the generic
  -- application printer still sees the constant. Never trust the text alone.
  let plain := renamed.replace fun t =>
    if t.isConst then some (.mdata {} t) else none
  let rawApp ← withOptions (fun o => (noNotationProbePpOpts o).setBool `pp.fullNames true)
    (ppExpr plain)
  if ← roundTripIsDefEq e rawApp.pretty levelParams then
    return (rawApp.pretty, true)
  return (s1b, false)

private def stripWs (s : String) : String :=
  let cs := s.toList.dropWhile Char.isWhitespace
  String.ofList (cs.reverse.dropWhile Char.isWhitespace).reverse

private def ppExplicitExcerpt (e : Expr) (maxChars : Nat := 3000) : MetaM String := do
  let fmt ← withOptions (fun o => o.setBool `pp.explicit true) (ppExpr e)
  let s := fmt.pretty
  if s.length > maxChars then
    return toString (s.take maxChars) ++ " ..."
  else
    return s

private def exprContainsFVar (e : Expr) (fvarId : FVarId) : Bool :=
  Option.isSome <| e.find? fun sub =>
    match sub with
    | .fvar id => id == fvarId
    | _ => false

private def getNullaryEnumCtors (env : Environment) (dom : Expr) : Array String := Id.run do
  match dom.consumeMData with
  | .const tyName _ =>
    if tyName == ``Nat || tyName == ``Int || tyName == ``Bool || tyName == ``Unit || tyName == ``PUnit then
      return #[]
    match env.find? tyName with
    | some (.inductInfo iv) =>
      if iv.numParams != 0 || iv.numIndices != 0 || iv.ctors.isEmpty || iv.ctors.length > 8 then
        return #[]
      let mut ctors : Array String := #[]
      for c in iv.ctors do
        match env.find? c with
        | some ci =>
          match ci.type.consumeMData with
          | .const retTy _ =>
            if retTy != tyName then return #[]
            ctors := ctors.push c.toString
          | _ => return #[]
        | none => return #[]
      return ctors
    | _ => return #[]
  | _ => return #[]

private partial def peelForallsNotSafe
    (e : Expr)
    (acc : Array (FVarId × BinderInfoIR × Expr))
    (used : Std.HashSet String := {})
    (levelParams : List Name := [])
    (letFuel : Nat := 12)
    : MetaM (Array (FVarId × BinderInfoIR × Expr) × Expr × String) := do
  match e with
  | .letE _ _ val body _ =>
    if letFuel > 0 then
      peelForallsNotSafe (body.instantiate1 val) acc used levelParams (letFuel - 1)
    else
      let (conclStr, _) ← ppVerifiedProbeExprStr e used levelParams
      return (acc, e, conclStr)
  | .forallE name dom body bi =>
    let env ← getEnv
    let isP ← Meta.isProp dom
    let (domStr, _) ← ppVerifiedProbeExprStr dom used levelParams
    let enumCtors := if isP || bi.isInstImplicit then #[] else getNullaryEnumCtors env dom
    let (useName, used') :=
      if bi.isInstImplicit then
        (name, used)
      else if isP then
        -- Match the full type's hygienic renaming while preserving ordinary
        -- underscore-prefixed hypotheses used to signal intentional non-use.
        if name.hasMacroScopes || name.toString.contains '✝' ||
            (name.isAnonymous && body.hasLooseBVar 0) || used.contains name.toString then
          let fn := freshLocalName name used acc.size
          (fn, used.insert fn.toString)
        else
          (name, if name.isAnonymous then used else used.insert name.toString)
      else
        let fn := freshLocalName name used acc.size
        (fn, used.insert fn.toString)
    let info : BinderInfoIR := {
      name := useName.toString
      prettyType := domStr
      isProp := isP
      isInstance := bi.isInstImplicit
      binderKind := binderKindStr bi
      enumConstructors := enumCtors
    }
    Meta.withLocalDecl useName bi dom fun fvar => do
      let instantiated := body.instantiate1 fvar
      peelForallsNotSafe instantiated (acc.push (fvar.fvarId!, info, dom)) used' levelParams letFuel
  | _ =>
    let (conclStr, _) ← ppVerifiedProbeExprStr e used levelParams
    return (acc, e, conclStr)

private def isFalseLikeConclusion (e : Expr) : Bool :=
  match e.getAppFn with
  | .const n _ => n == ``False || n == ``Empty || n == ``PEmpty
  | _ => false

private def isNotConclusion (e : Expr) : Bool :=
  e.isAppOf ``Not

private def detectUnusedTypeBinders
    (binders : Array (FVarId × BinderInfoIR × Expr))
    (concl : Expr) : Array String := Id.run do
  let mut unused : Array String := #[]
  for i in [:binders.size] do
    let (fid, binfo, _) := binders[i]!
    if !binfo.isProp && !binfo.isInstance && binfo.binderKind == "default" then
      if !binfo.name.startsWith "_" && !binfo.name.startsWith "✝" then
        let mut used := exprContainsFVar concl fid
        if !used then
          for j in [i + 1 : binders.size] do
            let (_, _, nextDom) := binders[j]!
            if exprContainsFVar nextDom fid then
              used := true
        if !used then
          unused := unused.push binfo.name
  return unused

private partial def peelLeadingLambdas (e : Expr) (maxCount : Nat) (acc : Nat := 0)
    : Nat × Expr :=
  if acc >= maxCount then
    (acc, e)
  else
    match e.consumeMData with
    | .lam _ _ body _ => peelLeadingLambdas body maxCount (acc + 1)
    | other => (acc, other)

private def unwrapProofAux (env : Environment) (e : Expr) : Expr :=
  match e.consumeMData with
  | .const n _ =>
    match env.find? n with
    | some ci => (ci.value? (allowOpaque := true)).getD e
    | none => e
  | other => other

private def detectUnusedProofHyps
    (env : Environment)
    (binders : Array (FVarId × BinderInfoIR × Expr))
    (proofOpt : Option Expr)
    (usesSorry : Bool) : Array String := Id.run do
  if usesSorry then
    return #[]
  let some rawProof := proofOpt | return #[]
  let proof := unwrapProofAux env rawProof
  let (peeled, body) := peelLeadingLambdas proof binders.size
  let mut unused : Array String := #[]
  for i in [:peeled] do
    let (_, binfo, dom) := binders[i]!
    if binfo.isProp && !binfo.isInstance && !isTypeclassProp dom then
      let bvarIdx := peeled - 1 - i
      if !body.hasLooseBVar bvarIdx then
        if !binfo.name.startsWith "_" && (binfo.name.splitOn "._hyg.").length <= 1 then
          unused := unused.push binfo.name
  return unused

private structure PathContext where
  localBinders : Array BinderInfoIR := #[]
  pathConds : Array String := #[]
  usedNames : Std.HashSet String := {}
  fromLocalDef : Bool := false

private def pushPathCond (ctx : PathContext) (cond : String) : PathContext :=
  let c := stripWs cond
  if c.isEmpty || ctx.pathConds.contains c then ctx
  else { ctx with pathConds := ctx.pathConds.push c }

private def cleanScanBinderName (name : Name) (ctx : PathContext) : Name :=
  freshLocalName name ctx.usedNames ctx.localBinders.size

private structure ScanState where
  natSubExprs : Array String := #[]
  natSubSites : Array NatSubSignal := #[]
  divExprs : Array DivSignal := #[]
  unboundedSupInf : Array String := #[]
  suspiciousCoercions : Array String := #[]
  seenNatSub : Std.HashSet String := {}
  seenDiv : Std.HashSet String := {}
  seenSup : Std.HashSet String := {}
  seenCoer : Std.HashSet String := {}

private partial def scanExpr (e : Expr) (ctx : PathContext) (st : ScanState) : MetaM ScanState := do
  let mut st := st
  let fn := e.getAppFn
  let args := e.getAppArgs
  match fn with
  | .const n _ =>
    let s := shortNameOf n
    if n == ``Nat.sub && args.size >= 2 then
      let p ← ppProbeExprStr e ctx.usedNames
      let ctxKey := p ++ " || " ++ String.intercalate " && " ctx.pathConds.toList
      if !st.seenNatSub.contains ctxKey then
        let lhsStr ← ppProbeExprStr args[0]! ctx.usedNames
        let rhsStr ← ppProbeExprStr args[1]! ctx.usedNames
        let exprs' := if st.natSubExprs.contains p then st.natSubExprs else st.natSubExprs.push p
        st := { st with
          natSubExprs := exprs'
          natSubSites := st.natSubSites.push {
            lhsPretty := lhsStr
            rhsPretty := rhsStr
            exprPretty := p
            pathConds := ctx.pathConds
            localBinders := ctx.localBinders
            fromLocalDef := ctx.fromLocalDef
          }
          seenNatSub := st.seenNatSub.insert ctxKey
        }
    else if n == ``HSub.hSub && args.size >= 6 then
      let alpha := args[0]!
      if alpha.isConstOf ``Nat then
        let p ← ppProbeExprStr e ctx.usedNames
        let ctxKey := p ++ " || " ++ String.intercalate " && " ctx.pathConds.toList
        if !st.seenNatSub.contains ctxKey then
          let lhsStr ← ppProbeExprStr args[4]! ctx.usedNames
          let rhsStr ← ppProbeExprStr args[5]! ctx.usedNames
          let exprs' := if st.natSubExprs.contains p then st.natSubExprs else st.natSubExprs.push p
          st := { st with
            natSubExprs := exprs'
            natSubSites := st.natSubSites.push {
              lhsPretty := lhsStr
              rhsPretty := rhsStr
              exprPretty := p
              pathConds := ctx.pathConds
              localBinders := ctx.localBinders
              fromLocalDef := ctx.fromLocalDef
            }
            seenNatSub := st.seenNatSub.insert ctxKey
          }
    else if n == ``HDiv.hDiv && args.size >= 6 then
      let alpha := args[0]!
      let denom := args[5]!
      let domStr ← ppProbeExprStr alpha ctx.usedNames
      let denomStr ← ppProbeExprStr denom ctx.usedNames
      let exprStr ← ppProbeExprStr e ctx.usedNames
      let ctxKey := exprStr ++ " || " ++ String.intercalate " && " ctx.pathConds.toList
      if !st.seenDiv.contains ctxKey then
        st := { st with
          divExprs := st.divExprs.push {
            domainType := domStr
            denomPretty := denomStr
            isNonzeroLiteral := isNonzeroNumericLiteral denom
            exprPretty := exprStr
            pathConds := ctx.pathConds
            localBinders := ctx.localBinders
            fromLocalDef := ctx.fromLocalDef
          }
          seenDiv := st.seenDiv.insert ctxKey
        }
    else if n == ``Div.div && args.size >= 4 then
      let alpha := args[0]!
      let denom := args[3]!
      let domStr ← ppProbeExprStr alpha ctx.usedNames
      let denomStr ← ppProbeExprStr denom ctx.usedNames
      let exprStr ← ppProbeExprStr e ctx.usedNames
      let ctxKey := exprStr ++ " || " ++ String.intercalate " && " ctx.pathConds.toList
      if !st.seenDiv.contains ctxKey then
        st := { st with
          divExprs := st.divExprs.push {
            domainType := domStr
            denomPretty := denomStr
            isNonzeroLiteral := isNonzeroNumericLiteral denom
            exprPretty := exprStr
            pathConds := ctx.pathConds
            localBinders := ctx.localBinders
            fromLocalDef := ctx.fromLocalDef
          }
          seenDiv := st.seenDiv.insert ctxKey
        }
    else if s == "sSup" || s == "iSup" || s == "sInf" || s == "iInf" then
      let resTy ← try Meta.inferType e catch _ => pure (mkConst `Unit)
      let isCL ← do
        if ← isCompleteLatticeTypeM resTy then
          pure true
        else if args.size >= 1 && (s == "iSup" || s == "iInf" || s == "sSup" || s == "sInf") then
          if ← isCompleteLatticeTypeM args[0]! then
            pure true
          else if resTy.isForall then
            try Meta.forallTelescope resTy fun _ body => isCompleteLatticeTypeM body
            catch _ => pure false
          else
            pure false
        else if resTy.isForall then
          try Meta.forallTelescope resTy fun _ body => isCompleteLatticeTypeM body
          catch _ => pure false
        else
          pure false
      let label := n.toString
      if !isCL && !st.seenSup.contains label then
        st := { st with
          unboundedSupInf := st.unboundedSupInf.push label
          seenSup := st.seenSup.insert label
        }
      if e.isApp then
        for a in args do
          st ← scanExpr a ctx st
        return st
    else if s == "tsum" then
      let label := n.toString
      if !st.seenSup.contains label then
        st := { st with
          unboundedSupInf := st.unboundedSupInf.push label
          seenSup := st.seenSup.insert label
        }
    else if n == ``Int.toNat || s == "floor" || n == `Real.sqrt || n == `Real.log then
      let label := n.toString
      if !st.seenCoer.contains label then
        st := { st with
          suspiciousCoercions := st.suspiciousCoercions.push label
          seenCoer := st.seenCoer.insert label
        }
  | _ => pure ()

  -- Path-sensitive recursion for `And`, `Or`, `ite`, `dite`, `Nat.casesOn`, and Lean `match` expressions
  if fn.isConstOf ``And && args.size == 2 then
    st ← scanExpr args[0]! ctx st
    let pStr ← ppProbeExprStr args[0]! ctx.usedNames
    let ctxQ := pushPathCond ctx pStr
    st ← scanExpr args[1]! ctxQ st
    return st
  if fn.isConstOf ``Or && args.size == 2 then
    st ← scanExpr args[0]! ctx st
    let pStr ← ppProbeExprStr args[0]! ctx.usedNames
    let ctxQ := pushPathCond ctx s!"¬ ({pStr})"
    st ← scanExpr args[1]! ctxQ st
    return st
  if (fn.isConstOf ``ite || fn.isConstOf ``dite) && args.size >= 5 then
    st ← scanExpr args[1]! ctx st
    let cStr ← ppProbeExprStr args[1]! ctx.usedNames
    let ctxThen := pushPathCond ctx cStr
    let ctxElse := pushPathCond ctx s!"¬ ({cStr})"
    st ← scanExpr args[3]! ctxThen st
    st ← scanExpr args[4]! ctxElse st
    for i in [5 : args.size] do
      st ← scanExpr args[i]! ctx st
    return st
  if fn.isConstOf ``Nat.casesOn && args.size >= 4 then
    let disc := args[1]!
    st ← scanExpr disc ctx st
    let discStr ← ppProbeExprStr disc ctx.usedNames
    let ctxZero := pushPathCond ctx s!"({discStr}) = 0"
    st ← scanExpr args[2]! ctxZero st
    match args[3]! with
    | .lam kName kDom kBody kBi =>
      let useK := cleanScanBinderName kName ctx
      let kDomStr ← ppProbeExprStr kDom ctx.usedNames
      let binfo : BinderInfoIR := {
        name := useK.toString
        prettyType := kDomStr
        isProp := false
        isInstance := false
        binderKind := binderKindStr kBi
      }
      let ctxSucc := pushPathCond
        { ctx with
          localBinders := ctx.localBinders.push binfo
          usedNames := ctx.usedNames.insert useK.toString }
        s!"({discStr}) = ({useK.toString} + 1)"
      st ← Meta.withLocalDecl useK kBi kDom fun fvar =>
        scanExpr (kBody.instantiate1 fvar) ctxSucc st
    | other =>
      st ← scanExpr other (pushPathCond ctx s!"1 ≤ ({discStr})") st
    for i in [4 : args.size] do
      st ← scanExpr args[i]! ctx st
    return st
  if let .const fnName lvls := fn then
    if let some mi ← Meta.getMatcherInfo? fnName then
      if args.size >= mi.getFirstAltPos + mi.numAlts then
        let fnInfo ← getConstInfo fnName
        let mut discrs : Array (Expr × String) := #[]
        for dIdx in [:mi.numDiscrs] do
          let dExpr := args[mi.getFirstDiscrPos + dIdx]!
          st ← scanExpr dExpr ctx st
          let dStr ← ppProbeExprStr dExpr ctx.usedNames
          discrs := discrs.push (dExpr, dStr)
        let rec peelAlt
            (rem : Nat)
            (altE : Expr)
            (expTy : Expr)
            (mFVar : Expr)
            (c : PathContext)
            (s : ScanState) : MetaM ScanState := do
          if rem == 0 then
            let mut cAlt := c
            if expTy.getAppFn == mFVar then
              let pats := expTy.getAppArgs
              for dIdx in [:min discrs.size pats.size] do
                let pat := pats[dIdx]!
                let (dExpr, dStr) := discrs[dIdx]!
                if pat != dExpr && !exprContainsFVar pat mFVar.fvarId! then
                  let patStr ← ppProbeExprStr pat cAlt.usedNames
                  cAlt := pushPathCond cAlt s!"({dStr}) = ({patStr})"
            return (← scanExpr altE cAlt s)
          else
            match altE, expTy with
            | .lam pName pDom pBody pBi, .forallE _ _ eBody _ =>
              let s1 ← scanExpr pDom c s
              let isP ← Meta.isProp pDom
              let domStr ← ppProbeExprStr pDom c.usedNames
              if isP && !pBi.isInstImplicit then
                let c' := pushPathCond c domStr
                Meta.withLocalDecl pName pBi pDom fun fvar =>
                  peelAlt (rem - 1) (pBody.instantiate1 fvar) (eBody.instantiate1 fvar) mFVar c' s1
              else if pDom.isConstOf ``Unit || pDom.isConstOf ``PUnit then
                Meta.withLocalDecl pName pBi pDom fun fvar =>
                  peelAlt (rem - 1) (pBody.instantiate1 fvar) (eBody.instantiate1 fvar) mFVar c s1
              else
                let useName := if pBi.isInstImplicit then pName else cleanScanBinderName pName c
                let binfo : BinderInfoIR := {
                  name := useName.toString
                  prettyType := domStr
                  isProp := isP
                  isInstance := pBi.isInstImplicit
                  binderKind := binderKindStr pBi
                }
                let c' := { c with
                  localBinders := c.localBinders.push binfo
                  usedNames := if pBi.isInstImplicit then c.usedNames else c.usedNames.insert useName.toString
                }
                Meta.withLocalDecl useName pBi pDom fun fvar =>
                  peelAlt (rem - 1) (pBody.instantiate1 fvar) (eBody.instantiate1 fvar) mFVar c' s1
            | _, _ => scanExpr altE c s
        let mut mTy := fnInfo.instantiateTypeLevelParams lvls
        let mut okPre := true
        let mut preArgs : Array Expr := #[]
        for k in [:mi.getFirstAltPos] do
          if k < mi.getMotivePos then
            match mTy with
            | .forallE _ _ b _ => mTy := b.instantiate1 args[k]!
            | _ => okPre := false
          else if k > mi.getMotivePos then
            preArgs := preArgs.push args[k]!
        if okPre then
          match mTy with
          | .forallE mName mDom mBody mBi =>
            st ← Meta.withLocalDecl mName mBi mDom fun mFVar => do
              let mut curTy := mBody.instantiate1 mFVar
              for pa in preArgs do
                match curTy with
                | .forallE _ _ b _ => curTy := b.instantiate1 pa
                | _ => pure ()
              let mut stLoc := st
              for altIdx in [:mi.numAlts] do
                let altE := args[mi.getFirstAltPos + altIdx]!
                let numP := mi.altNumParams[altIdx]!
                match curTy with
                | .forallE _ altExpTy restTy _ =>
                  curTy := restTy.instantiate1 altE
                  stLoc ← peelAlt numP altE altExpTy mFVar ctx stLoc
                | _ =>
                  stLoc ← scanExpr altE ctx stLoc
              return stLoc
          | _ =>
            for altIdx in [:mi.numAlts] do
              st ← scanExpr args[mi.getFirstAltPos + altIdx]! ctx st
        else
          for altIdx in [:mi.numAlts] do
            st ← scanExpr args[mi.getFirstAltPos + altIdx]! ctx st
        for i in [mi.getFirstAltPos + mi.numAlts : args.size] do
          st ← scanExpr args[i]! ctx st
        return st

  match e with
  | .app f a =>
    st ← scanExpr f ctx st
    st ← scanExpr a ctx st
    return st
  | .lam name dom body bi =>
    st ← scanExpr dom ctx st
    let isP ← Meta.isProp dom
    let domStr ← ppProbeExprStr dom ctx.usedNames
    if isP && !bi.isInstImplicit then
      let sName := name.toString
      let isNamed := !name.isAnonymous && !name.hasMacroScopes && !sName.startsWith "_" && !sName.contains '✝'
      if isNamed then
        let useName := cleanScanBinderName name ctx
        let binfo : BinderInfoIR := {
          name := useName.toString
          prettyType := domStr
          isProp := true
          isInstance := false
          binderKind := binderKindStr bi
        }
        let ctx' := pushPathCond
          { ctx with
            localBinders := ctx.localBinders.push binfo
            usedNames := ctx.usedNames.insert useName.toString }
          domStr
        Meta.withLocalDecl useName bi dom fun fvar =>
          scanExpr (body.instantiate1 fvar) ctx' st
      else
        let ctx' := pushPathCond ctx domStr
        Meta.withLocalDecl name bi dom fun fvar =>
          scanExpr (body.instantiate1 fvar) ctx' st
    else
      let useName := if bi.isInstImplicit then name else cleanScanBinderName name ctx
      let binfo : BinderInfoIR := {
        name := useName.toString
        prettyType := domStr
        isProp := isP
        isInstance := bi.isInstImplicit
        binderKind := binderKindStr bi
      }
      let ctx' := { ctx with
        localBinders := ctx.localBinders.push binfo
        usedNames := if bi.isInstImplicit then ctx.usedNames else ctx.usedNames.insert useName.toString
      }
      Meta.withLocalDecl useName bi dom fun fvar =>
        scanExpr (body.instantiate1 fvar) ctx' st
  | .forallE name dom body bi =>
    st ← scanExpr dom ctx st
    let isP ← Meta.isProp dom
    let domStr ← ppProbeExprStr dom ctx.usedNames
    if isP && !bi.isInstImplicit then
      let sName := name.toString
      let isNamed := !name.isAnonymous && !name.hasMacroScopes && !sName.startsWith "_" && !sName.contains '✝'
      if isNamed then
        let useName := cleanScanBinderName name ctx
        let binfo : BinderInfoIR := {
          name := useName.toString
          prettyType := domStr
          isProp := true
          isInstance := false
          binderKind := binderKindStr bi
        }
        let ctx' := pushPathCond
          { ctx with
            localBinders := ctx.localBinders.push binfo
            usedNames := ctx.usedNames.insert useName.toString }
          domStr
        Meta.withLocalDecl useName bi dom fun fvar =>
          scanExpr (body.instantiate1 fvar) ctx' st
      else
        let ctx' := pushPathCond ctx domStr
        Meta.withLocalDecl name bi dom fun fvar =>
          scanExpr (body.instantiate1 fvar) ctx' st
    else
      let useName := if bi.isInstImplicit then name else cleanScanBinderName name ctx
      let binfo : BinderInfoIR := {
        name := useName.toString
        prettyType := domStr
        isProp := isP
        isInstance := bi.isInstImplicit
        binderKind := binderKindStr bi
      }
      let ctx' := { ctx with
        localBinders := ctx.localBinders.push binfo
        usedNames := if bi.isInstImplicit then ctx.usedNames else ctx.usedNames.insert useName.toString
      }
      Meta.withLocalDecl useName bi dom fun fvar =>
        scanExpr (body.instantiate1 fvar) ctx' st
  | .letE name ty val body _ =>
    st ← scanExpr ty ctx st
    st ← scanExpr val ctx st
    let isP ← Meta.isProp ty
    let tyStr ← ppProbeExprStr ty ctx.usedNames
    let valStr ← ppProbeExprStr val ctx.usedNames
    let useName := cleanScanBinderName name ctx
    let ctx' :=
      if isP then
        pushPathCond ctx tyStr
      else
        let binfo : BinderInfoIR := {
          name := useName.toString
          prettyType := tyStr
          isProp := false
          isInstance := false
          binderKind := "default"
        }
        let c1 := { ctx with
          localBinders := ctx.localBinders.push binfo
          usedNames := ctx.usedNames.insert useName.toString
        }
        pushPathCond c1 s!"{useName.toString} = ({valStr})"
    Meta.withLocalDecl useName .default ty fun fvar =>
      scanExpr (body.instantiate1 fvar) ctx' st
  | .mdata _ inner => scanExpr inner ctx st
  | .proj _ _ inner => scanExpr inner ctx st
  | _ => return st

private def checkHasSupBoundHyp (binders : Array (FVarId × BinderInfoIR × Expr))
    : Bool := Id.run do
  let mut hasSupBound := false
  for (_, binfo, dom) in binders do
    if binfo.isProp then
      let consts := dom.getUsedConstants
      for c in consts do
        let s := shortNameOf c
        if s == "BddAbove" || s == "BddBelow" || s == "Summable" ||
           s == "Finite" || s == "Fintype" then
          hasSupBound := true
  return hasSupBound

/-- The compiled body may just call a private worker such as `f._unary`. Keep
    the original body for probes, and obtain the defining equations from Lean
    for model context. Do not expose generated helper declarations as targets. -/
private def recursiveEquations (name : Name) : MetaM (Array String × Array Name) := do
  unless ← isRecursiveDefinition name do return (#[], #[])
  try
    withoutModifyingEnv do
      let some names ← getEqnsFor? name | return (#[], #[])
      let mut equations := #[]
      let mut deps := #[]
      for eqn in names do
        let type := (← getConstInfo eqn).type
        equations := equations.push (← ppExprStr type)
        deps := deps ++ type.getUsedConstants
      return (equations, deps)
  catch _ =>
    -- Equations may be unavailable across module boundaries.
    return (#[], #[])

private partial def collectLocalDefs
    (env : Environment)
    (extraRoots : List Name)
    (roots : Array Name)
    (maxDepth : Nat := 5)
    (maxDefs : Nat := 24)
    : MetaM (Array LocalDefIR × Array Expr × Array Name) := do
  let mut visited : Std.HashSet Name := {}
  let mut queue : Array (Name × Nat) := roots.map fun r => (r, 0)
  let mut out : Array LocalDefIR := #[]
  let mut bodies : Array Expr := #[]
  let mut rawNames : Array Name := #[]
  let mut idx := 0
  while idx < queue.size && out.size < maxDefs do
    let (name, depth) := queue[idx]!
    idx := idx + 1
    if visited.contains name || depth > maxDepth then
      continue
    visited := visited.insert name
    if !isLocalDecl env extraRoots name then
      continue
    let some cinfo := env.find? name | continue
    let (kind, bodyExpr?, nextConsts, structFields) :=
      match cinfo with
      | .defnInfo v =>
        ("def", some v.value, v.type.getUsedConstants ++ v.value.getUsedConstants, #[])
      | .inductInfo v =>
        if isStructure env name then
          let fields := getStructureFieldsFlattened env name (includeSubobjectFields := false)
          let fieldStrs := fields.map Name.toString
          let ctorConsts := v.ctors.foldl (init := #[]) fun acc c =>
            match env.find? c with
            | some ci => acc ++ ci.type.getUsedConstants
            | none => acc
          ("structure", none, v.type.getUsedConstants ++ ctorConsts, fieldStrs)
        else
          ("inductive", none, v.type.getUsedConstants, #[])
      | .opaqueInfo v =>
        ("opaque", some v.value, v.type.getUsedConstants ++ v.value.getUsedConstants, #[])
      | .axiomInfo v =>
        ("axiom", none, v.type.getUsedConstants, #[])
      | _ => ("other", none, #[], #[])
    if kind == "def" || kind == "structure" || kind == "inductive" || kind == "opaque" || kind == "axiom" then
      let aliasName := s!"LocalDef_{out.size + 1}"
      let tyStr ← ppExprStr cinfo.type
      let bodyStr ←
        if kind == "structure" then
          let fields := getStructureFieldsFlattened env name (includeSubobjectFields := false)
          let mut fieldLines : Array String := #[]
          for f in fields do
            let projName := name ++ f
            match env.find? projName with
            | some pi =>
              let pTy ← ppExprStr pi.type
              fieldLines := fieldLines.push s!"{f} : {pTy}"
            | none =>
              fieldLines := fieldLines.push f.toString
          pure ("structure { " ++ String.intercalate "; " fieldLines.toList ++ " }")
        else
          match bodyExpr? with
          | some b => ppExprStr b
          | none => pure "<inductive/axiom>"
      let uName := userVisibleName name
      let (equations, equationDeps) ←
        if kind == "def" then recursiveEquations name else pure (#[], #[])
      out := out.push {
        name := uName.toString
        alias := aliasName
        kind := kind
        prettyType := tyStr
        prettyBody := bodyStr
        equations := equations
        shadowsStandard := shadowsStandardName uName
        structureFields := structFields
      }
      rawNames := rawNames.push name
      if let some b := bodyExpr? then
        bodies := bodies.push b
      for nc in nextConsts ++ equationDeps do
        if !visited.contains nc && isLocalDecl env extraRoots nc then
          queue := queue.push (nc, depth + 1)
  return (out, bodies, rawNames)

open Lean.Elab.Term in
elab "collectAxiomsCompat " root:term : term => do
  let env ← getEnv
  if env.contains `Lean.collectAxiomsCore then
    elabTerm (← `(Lean.collectAxioms $root (onUnresolved := .ignore))) none
  else
    elabTerm (← `(Lean.collectAxioms $root)) none

private def collectAxiomsM (root : Name) : MetaM (Array String) := do
  let raw ← collectAxiomsCompat root
  let mut seen : Std.HashSet String := {}
  for ax in raw do
    seen := seen.insert ax.toString
  return seen.toArray.qsort (· < ·)

private def isZeroNatExpr (e : Expr) : Bool :=
  match e.nat? with
  | some 0 => true
  | _ =>
    match e.getAppFn with
    | .const ``OfNat.ofNat _ =>
      let args := e.getAppArgs
      args.size >= 2 && args[1]!.nat? == some 0
    | .const ``Nat.zero _ => true
    | _ => false

private def isNatNonnegConclusion (concl : Expr) : Bool :=
  let fn := concl.getAppFn
  let args := concl.getAppArgs
  match fn with
  | .const ``LE.le _ =>
    args.size >= 4 && args[0]!.isConstOf ``Nat && isZeroNatExpr args[2]!
  | .const ``GE.ge _ =>
    args.size >= 4 && args[0]!.isConstOf ``Nat && isZeroNatExpr args[3]!
  | _ => false

private def isSyntacticTautology (concl : Expr) : Bool :=
  let fn := concl.getAppFn
  let args := concl.getAppArgs
  match fn with
  | .const ``True _ => true
  | .const ``Eq _ => args.size >= 3 && args[1]! == args[2]!
  | .const ``Iff _ => args.size >= 2 && args[0]! == args[1]!
  | _ => false

private def trustedAxioms : List String :=
  ["propext", "Classical.choice", "Quot.sound", "sorryAx"]

private def strictFoundationalAxioms : List String :=
  ["propext", "Classical.choice", "Quot.sound"]

private def filterUntrustedAxioms (axioms : Array String) : Array String :=
  axioms.filter fun ax => !trustedAxioms.contains ax

private structure TcbSignals where
  implementedByDecls : Array String := #[]
  csimpDecls : Array String := #[]
  localExternDecls : Array String := #[]
  unsafeDecls : Array String := #[]
  csimpSmuggledAxioms : Array String := #[]

private partial def collectTcbSignalsM
    (env : Environment)
    (extraRoots : List Name)
    (root : Name) : MetaM TcbSignals := do
  let csimpMap := (Compiler.CSimp.ext.getState env).map
  let mut visited : Std.HashSet Name := {}
  let mut stack : Array Name := #[root]
  let mut implBy : Std.HashSet String := {}
  let mut csimpSet : Std.HashSet String := {}
  let mut externSet : Std.HashSet String := {}
  let mut unsafeSet : Std.HashSet String := {}
  let mut smuggled : Std.HashSet String := {}
  while !stack.isEmpty do
    let curr := stack.back!
    stack := stack.pop
    if visited.contains curr then
      continue
    visited := visited.insert curr

    let currIsLocal := isLocalDecl env extraRoots curr

    -- Check @[implemented_by target] (also catches `partial def` via `_unsafe_rec`)
    if let some impName := Compiler.getImplementedBy? env curr then
      if currIsLocal || isLocalDecl env extraRoots impName then
        let impAxioms ← collectAxiomsM impName
        let mut hasUntrusted := false
        for ax in impAxioms do
          if !strictFoundationalAxioms.contains ax then
            hasUntrusted := true
            smuggled := smuggled.insert s!"{impName}: {ax}"
        if !(isCompilerCtorIdxImpl env curr impName && !hasUntrusted) then
          implBy := implBy.insert s!"{curr} -> {impName}"
        if !visited.contains impName then
          stack := stack.push impName

    -- Check @[csimp] replacement rules (catches csimp + native_decide axiom smuggling)
    if let some entry := csimpMap.find? curr then
      let entryIsLocal :=
        currIsLocal || isLocalDecl env extraRoots entry.thmName || isLocalDecl env extraRoots entry.toDeclName
      if entryIsLocal then
        csimpSet := csimpSet.insert s!"{curr} -> {entry.toDeclName} (via {entry.thmName})"
        for targetDecl in #[entry.thmName, entry.toDeclName] do
          let subAxioms ← collectAxiomsM targetDecl
          for ax in subAxioms do
            if !strictFoundationalAxioms.contains ax then
              smuggled := smuggled.insert s!"{targetDecl}: {ax}"
          if !visited.contains targetDecl then
            stack := stack.push targetDecl

    -- Check project-local @[extern]
    if currIsLocal && isExtern env curr then
      externSet := externSet.insert curr.toString

    match env.find? curr with
    | some cinfo =>
      if currIsLocal && cinfo.isUnsafe then
        unsafeSet := unsafeSet.insert curr.toString
      -- Traverse transitive dependencies (walk into local decls and direct roots)
      if curr == root || currIsLocal then
        for c in cinfo.type.getUsedConstants do
          if !visited.contains c then stack := stack.push c
        if let some v := cinfo.value? (allowOpaque := true) then
          for c in v.getUsedConstants do
            if !visited.contains c then stack := stack.push c
    | none => pure ()

  return {
    implementedByDecls := implBy.toArray.qsort (· < ·)
    csimpDecls := csimpSet.toArray.qsort (· < ·)
    localExternDecls := externSet.toArray.qsort (· < ·)
    unsafeDecls := unsafeSet.toArray.qsort (· < ·)
    csimpSmuggledAxioms := smuggled.toArray.qsort (· < ·)
  }

private def collectUniqueConstants (exprs : Array Expr) : Array String := Id.run do
  let mut seen : Std.HashSet String := {}
  for e in exprs do
    for c in e.getUsedConstants do
      if !c.isInternal && !c.isInternalDetail then
        seen := seen.insert c.toString
  return seen.toArray.qsort (· < ·)

private def isSyntheticExampleName (n : Name) : Bool :=
  (shortNameOf (userVisibleName n)).startsWith "__lf_example_L"

private def displayNameForDecl (n : Name) : String :=
  let u := userVisibleName n
  let s := shortNameOf u
  if s.startsWith "__lf_example_L" then
    let suffix := toString (s.drop "__lf_example_".length)
    match u with
    | .str .anonymous _ => s!"example@{suffix}"
    | .str pre _ => s!"{pre}.example@{suffix}"
    | _ => s!"example@{suffix}"
  else
    u.toString

private def nativeCheckVacuity
    (declType : Expr)
    (localDefNames : Array Name) : MetaM Bool := do
  let env ← getEnv
  let defSet : Std.HashSet Name := localDefNames.foldl (init := {}) fun acc n =>
    match env.find? n with
    | some (.defnInfo _) => acc.insert n
    | _ => acc
  let expandedType ←
    if defSet.isEmpty then pure declType
    else Meta.deltaExpand declType fun n => defSet.contains n
  Meta.forallTelescope expandedType fun xs body => do
    if isFalseLikeConclusion body || isNotConclusion body then
      return false
    let mut hasPropHyp := false
    for x in xs do
      let xTy ← Meta.inferType x
      if ← Meta.isProp xTy then
        hasPropHyp := true
    if !hasPropHyp then
      return false
    let goalType ← Meta.mkForallFVars xs (mkConst ``False)
    let tacticSrc := "(intros; first | contradiction | omega | (simp_all; done) | grind)"
    match Parser.runParserCategory env `tactic tacticSrc "<lean-faith-native-vac>" with
    | .error _ => return false
    | .ok tacStx =>
      withOptions (fun o => o.set `maxHeartbeats (30000 : Nat)) do
        try
          let mvar ← Meta.mkFreshExprMVar goalType
          let termM : Elab.Term.TermElabM Bool := do
            let goals ← Elab.Tactic.run mvar.mvarId! (Elab.Tactic.evalTactic tacStx)
            if !goals.isEmpty then
              return false
            let proof ← instantiateMVars mvar
            if proof.hasSorry || proof.hasMVar then
              return false
            Meta.check proof
            return true
          let (ok, _) ← termM.run {} {}
          return ok
        catch _ =>
          return false

private def inspectDeclaration
    (env : Environment)
    (extraRoots : List Name)
    (name : Name)
    (cinfo : ConstantInfo)
    (autoImplicitVars : Array String := #[])
    (isExample : Bool := false)
    (dispNameOverride : Option String := none)
    : MetaM DeclIR := do
  let kind :=
    if isExample || isSyntheticExampleName name then "example"
    else match cinfo with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "def"
      | .opaqueInfo _ => "opaque"
      | .axiomInfo _ => "axiom"
      | _ => "other"
  let isPriv := isPrivateName name
  let isMacroGen := name.hasMacroScopes
  let dispName := dispNameOverride.getD (displayNameForDecl name)
  let proofOpt := cinfo.value? (allowOpaque := true)
  let axioms ← collectAxiomsM name
  let usesSorry := axioms.contains "sorryAx"
  let untrusted := filterUntrustedAxioms axioms
  let docOpt ← findDocString? env name
  let prettyType ← ppExprStr cinfo.type
  let (probeType, probeTypeVerified) ← ppVerifiedProbeExprStr cinfo.type {} cinfo.levelParams
  let levelParams := cinfo.levelParams.toArray.map (·.toString)
  let explicitExcerpt ← ppExplicitExcerpt cinfo.type
  let (bindersFull, concl, conclPretty) ← peelForallsNotSafe cinfo.type #[] {} cinfo.levelParams
  let conclIsFalse := isFalseLikeConclusion concl
  let conclIsNot := isNotConclusion concl
  let conclIsNatNonneg := isNatNonnegConclusion concl
  let conclIsTaut := isSyntacticTautology concl
  let unusedType := detectUnusedTypeBinders bindersFull concl
  let unusedHyps := detectUnusedProofHyps env bindersFull proofOpt usesSorry
  let hasSupBound := checkHasSupBoundHyp bindersFull
  let (localDefs, _, localRawNames) ← collectLocalDefs env extraRoots cinfo.type.getUsedConstants
  let hasHygDef := localRawNames.any (·.hasMacroScopes)
  let nativeVac ←
    if hasHygDef || (isMacroGen && !probeTypeVerified) then
      nativeCheckVacuity cinfo.type localRawNames
    else
      pure false
  let tcb ← collectTcbSignalsM env extraRoots name
  let usedConsts := collectUniqueConstants #[cinfo.type]
  let premiseExprs := bindersFull.filterMap fun (_, binfo, dom) =>
    if binfo.isProp then some dom else none
  let premiseConsts := collectUniqueConstants premiseExprs
  let mut scanSt : ScanState := {}
  scanSt ← scanExpr cinfo.type { fromLocalDef := false } scanSt
  let binderIRs := bindersFull.map fun (_, b, _) => b
  let mut openNs := name.getPrefix
  while !openNs.isAnonymous && !env.isNamespace openNs do
    openNs := openNs.getPrefix
  let openNsStr := if openNs.isAnonymous then "" else openNs.toString
  return {
    schemaVersion := "0.5"
    declName := dispName
    kind := kind
    isPrivate := isPriv
    isMacroGenerated := isMacroGen
    hasHygienicLocalDef := hasHygDef
    nativeVacuityProved := nativeVac
    usesSorry := usesSorry
    axiomsUsed := axioms
    docstring := docOpt
    prettyType := prettyType
    probeType := probeType
    probeTypeVerified := probeTypeVerified
    openNamespace := openNsStr
    levelParams := levelParams
    explicitTypeExcerpt := explicitExcerpt
    binders := binderIRs
    conclusionPretty := conclPretty
    conclusionIsFalse := conclIsFalse
    conclusionIsNot := conclIsNot
    localDefs := localDefs
    astSignals := {
      natSubExprs := scanSt.natSubExprs
      natSubSites := scanSt.natSubSites
      divExprs := scanSt.divExprs
      unboundedSupInf := scanSt.unboundedSupInf
      supCheckedInKernel := true
      hasSupBoundHyp := hasSupBound
      suspiciousCoercions := scanSt.suspiciousCoercions
      unusedTypeBinders := unusedType
      unusedProofHyps := unusedHyps
      conclusionIsNatNonneg := conclIsNatNonneg
      conclusionIsTautology := conclIsTaut
      untrustedAxioms := untrusted
      usedConstants := usedConsts
      premiseConstants := premiseConsts
      implementedByDecls := tcb.implementedByDecls
      csimpDecls := tcb.csimpDecls
      localExternDecls := tcb.localExternDecls
      unsafeDecls := tcb.unsafeDecls
      csimpSmuggledAxioms := tcb.csimpSmuggledAxioms
      autoImplicitVars := autoImplicitVars
    }
  }

private def isSyntaxMacroBoilerplateType (ty : Expr) : Bool :=
  match ty.getAppFn with
  | .const n _ =>
    n == `Lean.Macro || n == `Lean.ParserDescr || n == `Lean.TrailingParserDescr ||
    n == `Lean.Elab.Command.CommandElab || n == `Lean.Elab.Term.TermElab ||
    n == `Lean.Elab.Tactic.Tactic || n == `Lean.Parser.Category
  | _ => false

private def constKindStr (cinfo : ConstantInfo) : String :=
  match cinfo with
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "def"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"
  | .axiomInfo _ => "axiom"
  | .quotInfo _ => "quot"

/-- Metadata-driven classifier for whether a constant in `Environment` should be excluded from
target-declaration auditing. NEVER excludes a source-positioned (`hasDeclRange`) user theorem
by name; identifies compiler-generated auxiliaries strictly via `Environment` metadata and
generation provenance (`isProjectionFn`, `isConstructor`, `isAuxRecursor`, `isNoConfusion`,
`isMatcherCore`, parent ctor/auxRec provenance). When uncertain, returns `none` (INCLUDE). -/
private def classifyConstExclusionM
    (env : Environment)
    (exampleNames : Std.HashSet Name)
    (name : Name)
    (cinfo : ConstantInfo)
    : MetaM (Option String) := do
  let isEx := exampleNames.contains name || isSyntheticExampleName name
  if isEx then
    let isP ← try Meta.isProp cinfo.type catch _ => pure false
    return if isP then none else some "non_prop_example"
  if env.isProjectionFn name then
    return some "structure_projection"
  if env.isConstructor name then
    return some "inductive_constructor"
  if ← Meta.isInstance name then
    return some "typeclass_instance"

  let hasRng := (declRangeExt.find? env name).isSome
  if hasRng then
    match cinfo with
    | .thmInfo _ =>
      -- Hard rule: every source-positioned user theorem is ALWAYS audited regardless of its name.
      return none
    | .defnInfo _ | .opaqueInfo _ =>
      if isSyntaxMacroBoilerplateType cinfo.type then
        return some "syntax_macro_boilerplate"
      let isP ← try Meta.isProp cinfo.type catch _ => pure false
      return if isP then none else some "non_prop_definition"
    | .inductInfo _ => return some "inductive_type"
    | .axiomInfo _ => return some "axiom_decl"
    | _ => return some "compiler_recursor_aux"

  -- No source declaration range: inspect Environment metadata & generation provenance
  let u := userVisibleName name
  if u.isInternal || u.isInternalDetail then
    return some "lean_internal_aux"
  if isAuxRecursor env name || isRecCore env name || isCasesOnRecursor env name || isNoConfusion env name then
    return some "compiler_recursor_aux"
  if isMatcherCore env name then
    return some "compiler_matcher_aux"

  let parent := name.getPrefix
  if env.isConstructor parent then
    return some "inductive_ctor_aux"
  if isMatcherCore env parent then
    return some "compiler_matcher_aux"
  if isAuxRecursor env parent || isNoConfusion env parent || isCasesOnRecursor env parent || isRecCore env parent then
    return some "recursor_derived_aux"
  if isSyntaxMacroBoilerplateType cinfo.type then
    return some "syntax_macro_boilerplate"

  match cinfo with
  | .thmInfo _ =>
    match env.find? parent with
    | some (.inductInfo _) =>
      -- Compiler-generated helper theorem attached to an inductive type (e.g. `Color.ofNat_ctorIdx`),
      -- ONLY when `hasDeclRange == false` (user `theorem T.foo` always has `hasDeclRange == true`).
      return some "inductive_type_aux"
    | some (.defnInfo _) | some (.axiomInfo _) | some (.opaqueInfo _) =>
      let s := shortNameOf name
      if s == "congr_simp" || s == "congr_eq" || s.startsWith "congr_eq_" || s == "eq_def" then
        return some "compiler_eqn_or_congr_aux"
      return none
    | _ =>
      -- Uncertain provenance on a `.thmInfo` -> fail open to auditing (INCLUDE)
      return none
  | .defnInfo _ | .opaqueInfo _ =>
    let isP ← try Meta.isProp cinfo.type catch _ => pure false
    if isP then
      return none
    else
      match env.find? parent with
      | some (.inductInfo _) => return some "inductive_type_aux"
      | _ => return some "non_prop_definition"
  | .inductInfo _ => return some "inductive_type"
  | .axiomInfo _ => return some "axiom_decl"
  | _ => return some "compiler_recursor_aux"

private def isCompilerAuxForDefsM (env : Environment) (name : Name) (cinfo : ConstantInfo) : MetaM Bool := do
  if env.isProjectionFn name || env.isConstructor name then
    return true
  if isAuxRecursor env name || isRecCore env name || isCasesOnRecursor env name ||
     isNoConfusion env name || isMatcherCore env name then
    return true
  if isSyntaxMacroBoilerplateType cinfo.type then
    return true
  let hasRng := (declRangeExt.find? env name).isSome
  if hasRng then
    return false
  let u := userVisibleName name
  if u.isInternal || u.isInternalDetail then
    return true
  let parent := name.getPrefix
  if env.isConstructor parent then
    return true
  if isAuxRecursor env parent || isNoConfusion env parent || isCasesOnRecursor env parent || isRecCore env parent then
    return true
  match env.find? parent with
  | some (.inductInfo _) => return true
  | _ => return false

private def collectFileDefinitionsM
    (env : Environment)
    (addedConsts : Array Name)
    (exampleNames : Std.HashSet Name)
    : MetaM (Array LocalDefIR) := do
  let mut defs : Array LocalDefIR := #[]
  let mut names : Array (Name × ConstantInfo) := #[]
  for n in addedConsts do
    let some ci := env.find? n | continue
    if exampleNames.contains n || isSyntheticExampleName n then continue
    if ← isCompilerAuxForDefsM env n ci then continue
    match ci with
    | .axiomInfo _ =>
      names := names.push (n, ci)
    | .defnInfo _ | .inductInfo _ | .opaqueInfo _ =>
      if ← Meta.isInstance n then continue
      let isP ← try Meta.isProp ci.type catch _ => pure false
      if isP then continue
      names := names.push (n, ci)
    | _ => continue
  names := names.qsort fun a b => (userVisibleName a.1).toString < (userVisibleName b.1).toString
  for (n, ci) in names do
    let u := userVisibleName n
    let (kind, bodyStr, structFields) ← match ci with
      | .defnInfo v => pure ("def", ← ppExprStr v.value, #[])
      | .opaqueInfo v => pure ("opaque", ← ppExprStr v.value, #[])
      | .axiomInfo _ =>
        let isP ← try Meta.isProp ci.type catch _ => pure false
        pure (if isP then "prop_axiom" else "axiom", "<axiom>", #[])
      | .inductInfo v =>
        if isStructure env n then
          let fields := getStructureFieldsFlattened env n (includeSubobjectFields := false)
          let fieldStrs := fields.map Name.toString
          let mut fieldLines : Array String := #[]
          for f in fields do
            match env.find? (n ++ f) with
            | some pi =>
              let pTy ← ppExprStr pi.type
              fieldLines := fieldLines.push s!"{f} : {pTy}"
            | none =>
              fieldLines := fieldLines.push f.toString
          pure ("structure", "structure { " ++ String.intercalate "; " fieldLines.toList ++ " }", fieldStrs)
        else
          let mut ctorLines : Array String := #[]
          for c in v.ctors do
            match env.find? c with
            | some cci =>
              let cTy ← ppExprStr cci.type
              ctorLines := ctorLines.push s!"{shortNameOf c} : {cTy}"
            | none => ctorLines := ctorLines.push (shortNameOf c)
          pure ("inductive", "inductive { " ++ String.intercalate "; " ctorLines.toList ++ " }", #[])
      | _ => pure ("other", "", #[])
    let tyStr ← ppExprStr ci.type
    defs := defs.push {
      name := u.toString
      alias := s!"FileDef_{defs.size + 1}"
      kind := kind
      prettyType := tyStr
      prettyBody := bodyStr
      shadowsStandard := shadowsStandardName u
      structureFields := structFields
    }
  return defs

private def selectTargetDecls
    (env : Environment)
    (_isFileMode : Bool)
    (declFilter : Option String)
    (candidates : Array (Name × ConstantInfo))
    (exampleNames : Std.HashSet Name := {})
    : IO (Array (Name × ConstantInfo) × Array ExcludedConstIR) := do
  let coreCtx : Core.Context := {
    fileName := "<lean-faith-probe>"
    fileMap := default
    maxHeartbeats := 0
  }
  let coreState : Core.State := { env := env }
  let action : MetaM (Array (Name × ConstantInfo) × Array ExcludedConstIR) := do
    let mut selected : Array (Name × ConstantInfo) := #[]
    let mut excluded : Array ExcludedConstIR := #[]
    for (n, ci) in candidates do
      let exclReason? ← classifyConstExclusionM env exampleNames n ci
      let u := userVisibleName n
      let disp := displayNameForDecl n
      let hasRng := (declRangeExt.find? env n).isSome
      match declFilter with
      | some target =>
        let matchesTarget :=
          n.toString == target || u.toString == target || disp == target || shortNameOf u == target
        if matchesTarget then
          match exclReason? with
          | none => selected := selected.push (n, ci)
          | some r =>
            -- If user explicitly targeted a declaration by name, exclude only structural/compiler aux
            if r == "non_prop_definition" || r == "inductive_type" || r == "axiom_decl" then
              excluded := excluded.push { name := disp, kind := constKindStr ci, reason := r, hasDeclRange := hasRng }
            else
              selected := selected.push (n, ci)
      | none =>
        match exclReason? with
        | none => selected := selected.push (n, ci)
        | some r =>
          excluded := excluded.push { name := disp, kind := constKindStr ci, reason := r, hasDeclRange := hasRng }
    let sortedSel := selected.qsort fun a b => displayNameForDecl a.1 < displayNameForDecl b.1
    let sortedExcl := excluded.qsort fun a b => a.name < b.name
    return (sortedSel, sortedExcl)
  let (res, _) ← (action.run').toIO coreCtx coreState
  return res

private def runExtraction
    (env : Environment)
    (extraRoots : List Name)
    (isFileMode : Bool)
    (selected : Array (Name × ConstantInfo))
    (addedConsts : Array Name := #[])
    (autoImpMap : Std.HashMap Name (Array String) := {})
    (exampleNames : Std.HashSet Name := {})
    : IO (Array DeclIR × Array LocalDefIR) := do
  let coreCtx : Core.Context := {
    fileName := "<lean-faith-probe>"
    fileMap := default
    maxHeartbeats := 0
  }
  let coreState : Core.State := { env := env }
  let action : MetaM (Array DeclIR × Array LocalDefIR) := do
    let mut results : Array DeclIR := #[]
    let mut seenDisp : Std.HashMap String Nat := {}
    for (n, ci) in selected do
      let baseDisp := displayNameForDecl n
      let cnt := seenDisp.getD baseDisp 0 + 1
      seenDisp := seenDisp.insert baseDisp cnt
      let uniqueDisp := if cnt == 1 then baseDisp else s!"{baseDisp}#{cnt}"
      let ir ← inspectDeclaration env extraRoots n ci (autoImpMap.getD n #[]) (exampleNames.contains n) (some uniqueDisp)
      results := results.push ir
    let fileDefs ← if isFileMode then collectFileDefinitionsM env addedConsts exampleNames else pure #[]
    return (results, fileDefs)
  let (res, _) ← (action.run').toIO coreCtx coreState
  return res

structure CliArgs where
  mode : String := "file"
  targets : Array String := #[]
  declFilter : Option String := none
  extraRoots : List Name := []
  allowMetaExec : Bool := false
  requestFile : Option String := none

private def parseArgs (args : List String) : Except String CliArgs := do
  let rec loop (xs : List String) (st : CliArgs) : Except String CliArgs :=
    match xs with
    | [] =>
      if st.mode == "verify-negation" then
        if st.requestFile.isNone then
          throw "Missing required --request argument for verify-negation mode"
        else
          return st
      else if st.mode != "worker" && st.targets.isEmpty then
        throw "Missing required --file or --module argument"
      else
        return st
    | "--mode" :: m :: rest => loop rest { st with mode := m }
    | "--file" :: f :: rest =>
      let m := if st.mode == "batch" then "batch" else "file"
      loop rest { st with mode := m, targets := st.targets.push f }
    | "--module" :: m :: rest =>
      loop rest { st with mode := "olean", targets := st.targets.push m }
    | "--decl" :: d :: rest => loop rest { st with declFilter := some d }
    | "--request" :: r :: rest => loop rest { st with requestFile := some r }
    | "--allow-meta-exec" :: rest => loop rest { st with allowMetaExec := true }
    | "--extra-stdlib" :: csv :: rest =>
      let names := (csv.splitOn ",").filterMap fun s =>
        let t := stripWs s
        if t.isEmpty then none else some t.toName
      loop rest { st with extraRoots := st.extraRoots ++ names }
    | other :: _ => throw s!"Unknown argument: {other}"
  loop args {}

private def emitJson (out : ProbeOutput) : IO Unit := do
  IO.println (toJson out).compress

private def emitBatchJson (out : BatchProbeOutput) : IO Unit := do
  IO.println (toJson out).compress

private partial def exprHasImplicitBinder (e : Expr) : Bool :=
  match e with
  | .forallE _ _ body bi => bi == .implicit || exprHasImplicitBinder body
  | _ => false

private def extractAutoImplicitIdent (msgText : String) : Option String :=
  if (msgText.splitOn "autoImplicit").length <= 1 then
    none
  else
    let btParts := msgText.splitOn "`"
    if btParts.length >= 2 && !(stripWs btParts[1]!).isEmpty then
      some (stripWs btParts[1]!)
    else
      let sqParts := msgText.splitOn "'"
      if sqParts.length >= 2 && !(stripWs sqParts[1]!).isEmpty then
        some (stripWs sqParts[1]!)
      else
        none

private partial def syntaxContainsKind (stx : Syntax) (targetKind : Name) : Bool :=
  if stx.getKind == targetKind then
    true
  else
    match stx with
    | .node _ _ args => args.any fun a => syntaxContainsKind a targetKind
    | _ => false

private def isSkipKernelTCSetOption (stx : Syntax) : Bool :=
  if stx.getKind == `Lean.Parser.Command.set_option && stx.getNumArgs >= 2 then
    match stx[1] with
    | .ident _ _ optName _ =>
      if optName == `debug.skipKernelTC then
        let valStr := if stx.getNumArgs >= 4 then stripWs stx[3].prettyPrint.pretty else ""
        valStr != "false"
      else
        false
    | _ => false
  else
    false

private partial def hasSkipKernelTC (stx : Syntax) : Bool :=
  if isSkipKernelTCSetOption stx then
    true
  else
    match stx with
    | .node _ _ args => args.any hasSkipKernelTC
    | _ => false

private partial def stripSkipKernelTC (stx : Syntax) : Option Syntax :=
  if isSkipKernelTCSetOption stx then
    none
  else if stx.getKind == `Lean.Parser.Command.in && stx.getNumArgs >= 3 then
    if isSkipKernelTCSetOption stx[0] then
      stripSkipKernelTC stx[2]
    else
      match stripSkipKernelTC stx[2] with
      | some inner' => some (stx.setArg 2 inner')
      | none => none
  else
    some stx

private partial def findExampleAtomSpan (stx : Syntax) : Option (String.Pos.Raw × String.Pos.Raw) :=
  if stx.getKind == `Lean.Parser.Command.example && stx.getNumArgs >= 1 then
    match stx[0].getPos?, stx[0].getTailPos? with
    | some p1, some p2 => some (p1, p2)
    | _, _ => none
  else
    match stx with
    | .node _ _ args => args.findSome? findExampleAtomSpan
    | _ => none

private def sanitizeScopesNoSkipKernelTC (cstate : Elab.Command.State) : Bool × Elab.Command.State := Id.run do
  let mut found := false
  let mut newScopes : List Elab.Command.Scope := []
  for sc in cstate.scopes do
    if sc.opts.getBool `debug.skipKernelTC false then
      found := true
      newScopes := newScopes ++ [{ sc with opts := sc.opts.setBool `debug.skipKernelTC false }]
    else
      newScopes := newScopes ++ [sc]
  return (found, if found then { cstate with scopes := newScopes } else cstate)

private def blockedAttrNames : List Name :=
  [ `command_elab, `term_elab, `tactic
  , `builtin_command_elab, `builtin_term_elab, `builtin_tactic
  , `linter, `app_unexpander, `delab
  ]

private def syntaxContainsEval (stx : Syntax) : Bool :=
  syntaxContainsKind stx `Lean.Parser.Command.eval ||
  syntaxContainsKind stx `Lean.Parser.Command.evalBang

private partial def findBlockedMetaExec (stx : Syntax) : Option String :=
  let k := stx.getKind
  if k == `Lean.runCmd then some "run_cmd"
  else if k == `Lean.runMeta then some "run_meta"
  else if k == `Lean.runElab then some "run_elab"
  else if k == `Lean.Parser.Tactic.runTac then some "run_tac"
  else if k == `Lean.Parser.Term.elabToSyntax then some "elab_to_syntax"
  else if k == `Lean.Parser.Command.initialize then some "initialize"
  else if k == `Lean.Parser.Command.elab then some "elab"
  else if k == `Lean.Parser.Command.elab_rules then some "elab_rules"
  else if k == `Lean.Parser.Attr.simple && stx.getNumArgs >= 1 then
    match stx[0] with
    | .ident _ _ attrName _ =>
      if blockedAttrNames.contains attrName then some s!"@[{attrName}]"
      else none
    | _ => none
  else
    match stx with
    | .node _ _ args => args.findSome? findBlockedMetaExec
    | _ => none

private def checkExpandedMetaExec
    (cmdCtx : Elab.Command.Context)
    (cstate : Elab.Command.State)
    (stx : Syntax)
    (allowMetaExec : Bool := false) : IO (Option String) := do
  let checkM : Elab.Command.CommandElabM (Option String) := do
    let mut cur := stx
    for _ in [:12] do
      if hasSkipKernelTC cur then
        return some "skipKernelTC(macro)"
      if !allowMetaExec then
        if let some blocked := findBlockedMetaExec cur then
          return some blocked
      if syntaxContainsEval cur then
        return some "#eval(macro)"
      match ← Elab.liftMacroM (expandMacro? cur) with
      | some next => cur := next
      | none => return none
    if hasSkipKernelTC cur then
      return some "skipKernelTC(macro)"
    if !allowMetaExec then
      if let some blocked := findBlockedMetaExec cur then
        return some blocked
    if syntaxContainsEval cur then
      return some "#eval(macro)"
    return none
  match ← ((checkM.run cmdCtx).run cstate).toBaseIO with
  | .ok (res, _) => return res
  | .error _ => return none

private def nullStdinStream : IO.FS.Stream := {
  flush := pure ()
  read := fun _ => pure ByteArray.empty
  write := fun _ => pure ()
  getLine := pure ""
  putStr := fun _ => pure ()
  isTty := pure false
}

private def withIsolatedIO {α : Type} (x : IO α) : IO α := do
  let stderrStream ← IO.getStderr
  IO.withStdout stderrStream (IO.withStdin nullStdinStream x)

private structure AuditedElabResult where
  commandState : Elab.Command.State
  addedConsts : Array Name := #[]
  sourceThmCmds : Array (Nat × String × Array Name) := #[]
  exampleNames : Std.HashSet Name := {}
  kernelTCBypass : Bool := false
  kernelTCBypassLines : Array Nat := #[]
  evalSkippedCount : Nat := 0
  metaExecBlocked : Array String := #[]
  autoImplicitByConst : Std.HashMap Name Bool := {}

private def elabFastPrintAxioms (idStx : Syntax) : Elab.Command.CommandElabM Unit := do
  let name ← Elab.Command.liftCoreM (Lean.resolveGlobalConstNoOverload idStx)
  let axioms ← Elab.Command.liftTermElabM (collectAxiomsCompat name)
  let sorted := axioms.qsort (fun a b => a.toString < b.toString)
  if sorted.isEmpty then
    logInfo m!"'{name}' does not depend on any axioms"
  else
    let axList := String.intercalate ", " (sorted.toList.map (·.toString))
    logInfo m!"'{name}' depends on axioms: [{axList}]"

private def nonConstrainingTypeConsts : Std.HashSet Name :=
  Std.HashSet.emptyWithCapacity 12
    |>.insert ``Eq
    |>.insert ``HEq
    |>.insert ``Ne
    |>.insert ``Not
    |>.insert ``And
    |>.insert ``Or
    |>.insert ``Iff
    |>.insert ``Exists

private partial def exprContainsBVar (e : Expr) (idx : Nat) : Bool :=
  match e with
  | .bvar i => i == idx
  | .app f a => exprContainsBVar f idx || exprContainsBVar a idx
  | .lam _ t b _ => exprContainsBVar t idx || exprContainsBVar b (idx + 1)
  | .forallE _ t b _ => exprContainsBVar t idx || exprContainsBVar b (idx + 1)
  | .letE _ t v b _ => exprContainsBVar t idx || exprContainsBVar v idx || exprContainsBVar b (idx + 1)
  | .mdata _ b => exprContainsBVar b idx
  | .proj _ _ b => exprContainsBVar b idx
  | _ => false

private partial def bvarUsedAsDomainTypeArg (e : Expr) (idx : Nat) : Bool :=
  match e with
  | .app _ _ =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    let directHit :=
      match fn with
      | .const c _ =>
        !nonConstrainingTypeConsts.contains c && args.any (fun a => exprContainsBVar a idx)
      | _ => false
    directHit || bvarUsedAsDomainTypeArg fn idx || args.any (fun a => bvarUsedAsDomainTypeArg a idx)
  | .lam _ t b _ => bvarUsedAsDomainTypeArg t idx || bvarUsedAsDomainTypeArg b (idx + 1)
  | .forallE _ t b _ => bvarUsedAsDomainTypeArg t idx || bvarUsedAsDomainTypeArg b (idx + 1)
  | .letE _ t v b _ =>
    bvarUsedAsDomainTypeArg t idx || bvarUsedAsDomainTypeArg v idx || bvarUsedAsDomainTypeArg b (idx + 1)
  | .mdata _ b => bvarUsedAsDomainTypeArg b idx
  | .proj _ _ b => bvarUsedAsDomainTypeArg b idx
  | _ => false

/-- Return implicit/strictImplicit binder names of `ty` that could plausibly be `autoImplicit` typos.
    Excludes idiomatic `Type u` polymorphic parameters used as type arguments to domain type
    constructors or typeclasses (e.g., `[HasOp α]`, `MyProp Atom`, `TimeM T α`), while retaining
    all value-level, `Prop`-level, and unconstrained bare-type implicit binders. -/
private def collectSuspiciousImplicitBinders (ty : Expr) : Std.HashSet String :=
  let rec go (e : Expr) (acc : Std.HashSet String) : Std.HashSet String :=
    match e with
    | .forallE bname btype body bi =>
      let acc' :=
        if bi == .implicit || bi == .strictImplicit then
          let s := bname.toString
          if bname.isInternal || s.isEmpty || s.startsWith "_" then
            acc
          else
            let isTypeUniverseParam :=
              match btype with
              | .sort (.succ _) => true
              | _ => false
            if isTypeUniverseParam && bvarUsedAsDomainTypeArg body 0 then
              acc
            else
              acc.insert s
        else
          acc
      go body acc'
    | _ => acc
  go ty {}

private def posLe (l1 c1 l2 c2 : Nat) : Bool :=
  l1 < l2 || (l1 == l2 && c1 <= c2)

private def posSpanOverlaps (aSL aSC aEL aEC bSL bSC bEL bEC : Nat) : Bool :=
  posLe aSL aSC bEL bEC && posLe bSL bSC aEL aEC

private def autoImplicitOptVal (opts : Options) : Option Bool :=
  match opts.find? `autoImplicit with
  | some (.ofBool b) => some b
  | _ => none

private def restoreAutoImplicitOpt (opts : Options) (orig : Option Bool) : Options :=
  match orig with
  | some b => opts.setBool `autoImplicit b
  | none => opts.erase `autoImplicit

/-- Restore each surviving scope's `autoImplicit` option from the tail (outermost inward)
    so nested and parent scopes are never overwritten with the head scope's value. -/
private def restoreAutoImplicitScopes
    (origVals : List (Option Bool))
    (scopes : List Elab.Command.Scope) : List Elab.Command.Scope :=
  let rec go (os : List (Option Bool)) (cs : List Elab.Command.Scope) : List Elab.Command.Scope :=
    match os, cs with
    | o :: os', sc :: cs' =>
      { sc with opts := restoreAutoImplicitOpt sc.opts o } :: go os' cs'
    | [], cs' => cs'
    | _, [] => []
  (go origVals.reverse scopes.reverse).reverse

private def autoImplicitSetOptionValue? (stx : Syntax) : Option Bool :=
  if stx.getKind == `Lean.Parser.Command.set_option && stx.getNumArgs >= 4 then
    match stx.getArg 1 with
    | .ident _ _ optName _ =>
      if optName == `autoImplicit then
        let valStr := stripWs (stx.getArg 3).prettyPrint.pretty
        if valStr == "true" then some true
        else if valStr == "false" then some false
        else none
      else
        none
    | _ => none
  else
    none

private partial def effectiveAutoImplicitForCmd (scopeVal : Bool) (stx : Syntax) : Bool :=
  if stx.getKind == `Lean.Parser.Command.in && stx.getNumArgs >= 3 then
    let nextVal := (autoImplicitSetOptionValue? (stx.getArg 0)).getD scopeVal
    effectiveAutoImplicitForCmd nextVal (stx.getArg 2)
  else
    scopeVal

private partial def stripAutoImplicitTrueIn (stx : Syntax) : Syntax :=
  if stx.getKind == `Lean.Parser.Command.in && stx.getNumArgs >= 3 then
    match autoImplicitSetOptionValue? (stx.getArg 0) with
    | some true => stripAutoImplicitTrueIn (stx.getArg 2)
    | _ => stx.setArg 2 (stripAutoImplicitTrueIn (stx.getArg 2))
  else
    stx

private def isAutoImplicitScopeMutator (stx : Syntax) : Bool :=
  let k := stx.getKind
  k == `Lean.Parser.Command.section ||
  k == `Lean.Parser.Command.namespace ||
  k == `Lean.Parser.Command.end ||
  k == `Lean.Parser.Command.set_option

private def processCommandsAudited
    (_input : String)
    (inputCtx : Parser.InputContext)
    (parserState : Parser.ModuleParserState)
    (initState : Elab.Command.State)
    (captureExamples : Bool := true)
    (allowMetaExec : Bool := false)
    (fastPrintAxioms : Bool := false)
    (disableAutoImplicitRanges : Array (Nat × Nat × Nat × Nat) := #[])
    : IO AuditedElabResult := do
  let mut pstate := parserState
  let mut cstate := { initState with messages := {} }
  let mut allMessages : MessageLog := initState.messages
  let mut seenConsts : Std.HashSet Name :=
    initState.env.constants.map₂.foldl (init := {}) fun acc n _ => acc.insert n
  let mut addedConsts : Array Name := #[]
  let mut sourceThmCmds : Array (Nat × String × Array Name) := #[]
  let mut exampleNames : Std.HashSet Name := {}
  let mut skipBypass := false
  let mut skipLines : Array Nat := #[]
  let mut evalSkipped : Nat := 0
  let mut metaBlocked : Array String := #[]
  let mut exCounter : Nat := 0
  let mut autoImplicitByConst : Std.HashMap Name Bool := {}

  while true do
    let scope := cstate.scopes.head!
    let pmctx : Parser.ParserModuleContext := {
      env := cstate.env
      options := scope.opts
      currNamespace := scope.currNamespace
      openDecls := scope.openDecls
    }
    let (stx, pstate', msgs') := Parser.parseCommand inputCtx pmctx pstate {}
    pstate := pstate'
    allMessages := allMessages ++ msgs'
    cstate := { cstate with messages := {} }
    if Parser.isTerminalCommand stx then
      break

    -- 1. Never execute `#eval` or `#eval!` during static/kernel auditing
    if syntaxContainsEval stx then
      evalSkipped := evalSkipped + 1
      continue

    -- 2. Detect and refuse `set_option debug.skipKernelTC true` (ALWAYS blocked, even when allowMetaExec=true)
    let mut cmdStxOpt : Option Syntax := some stx
    if hasSkipKernelTC stx then
      skipBypass := true
      if let some pos := stx.getPos? then
        let line := (inputCtx.fileMap.toPosition pos).line
        if !skipLines.contains line then
          skipLines := skipLines.push line
      cmdStxOpt := stripSkipKernelTC stx

    let some cmdStx := cmdStxOpt | continue

    let cmdCtx : Elab.Command.Context := {
      fileName := inputCtx.fileName
      fileMap := inputCtx.fileMap
      snap? := none
      cancelTk? := none
    }

    -- 2b. Block elaboration-time meta-IO commands (`run_cmd`, `run_meta`, `run_elab`, `run_tac`,
    --     `initialize`, `elab`, `elab_rules`, `@[command_elab/term_elab/tactic]`, and macros
    --     expanding to any of them) unless explicitly permitted via trusted BASE config.
    let blockedOpt ←
      if !allowMetaExec then
        match findBlockedMetaExec cmdStx with
        | some b => pure (some b)
        | none => checkExpandedMetaExec cmdCtx cstate cmdStx false
      else
        checkExpandedMetaExec cmdCtx cstate cmdStx true
    if let some bKind := blockedOpt then
      if bKind == "#eval(macro)" then
        evalSkipped := evalSkipped + 1
      else if bKind == "skipKernelTC(macro)" then
        skipBypass := true
        if let some pos := cmdStx.getPos? then
          let line := (inputCtx.fileMap.toPosition pos).line
          if !skipLines.contains line then
            skipLines := skipLines.push line
      else
        let line :=
          match cmdStx.getPos? with
          | some p => (inputCtx.fileMap.toPosition p).line
          | none => 0
        let entry := s!"L{line}: {bKind}"
        if !metaBlocked.contains entry then
          metaBlocked := metaBlocked.push entry
      continue

    -- 3. Capture `example` commands by elaborating as named synthetic defs in the exact same scope
    let mut elaboratedExample := false
    if captureExamples then
      if let some (exStart, exEnd) := findExampleAtomSpan cmdStx then
        if let (some cmdStart, some cmdEnd) := (cmdStx.getPos?, cmdStx.getTailPos?) then
          exCounter := exCounter + 1
          let line := (inputCtx.fileMap.toPosition exStart).line
          let synName := s!"__lf_example_L{line}_{exCounter}"
          let srcStr := inputCtx.inputString
          let prefixPart := ({ str := srcStr, startPos := cmdStart, stopPos := exStart } : Substring.Raw).toString
          let suffixPart := ({ str := srcStr, startPos := exEnd, stopPos := cmdEnd } : Substring.Raw).toString
          let rewrittenSrc := prefixPart ++ s!"def {synName}" ++ suffixPart ++ "\n"
          let rwCtx := Parser.mkInputContext rewrittenSrc inputCtx.fileName
          let (rwStx, _, rwMsgs) := Parser.parseCommand rwCtx pmctx {} {}
          if !rwMsgs.hasErrors && !Parser.isTerminalCommand rwStx then
            let rwCmdCtx : Elab.Command.Context := {
              fileName := inputCtx.fileName
              fileMap := rwCtx.fileMap
              snap? := none
              cancelTk? := none
            }
            match ← (((Elab.Command.elabCommandTopLevel rwStx).run rwCmdCtx).run cstate).toBaseIO with
            | .ok (_, tryState) =>
              if !tryState.messages.hasErrors then
                let fullName := scope.currNamespace ++ Name.mkSimple synName
                if tryState.env.constants.map₂.contains fullName then
                  exampleNames := exampleNames.insert fullName
                else
                  for (cn, _) in tryState.env.constants.map₂.toList do
                    if shortNameOf (userVisibleName cn) == synName then
                      exampleNames := exampleNames.insert cn
                allMessages := allMessages ++ tryState.messages
                cstate := { tryState with messages := {} }
                elaboratedExample := true
            | .error _ => pure ()

    let mut cmdHadError := false
    let mut handledFastPrint := false
    if fastPrintAxioms && cmdStx.getKind == ``Lean.Parser.Command.printAxioms && cmdStx.getNumArgs >= 3 then
      handledFastPrint := true
      match ← (((elabFastPrintAxioms cmdStx[2]).run cmdCtx).run cstate).toBaseIO with
      | .ok (_, nextState) =>
        if nextState.messages.hasErrors then
          cmdHadError := true
        allMessages := allMessages ++ nextState.messages
        cstate := { nextState with messages := {} }
      | .error ex =>
        cmdHadError := true
        let msgStr ← ex.toMessageData.toString
        let errPos :=
          match cmdStx.getPos? with
          | some p => inputCtx.fileMap.toPosition p
          | none => { line := 1, column := 0 }
        let errMsg : Message := {
          fileName := inputCtx.fileName
          pos := errPos
          data := MessageData.ofFormat msgStr
          severity := .error
        }
        allMessages := allMessages.add errMsg

    let cmdScopeAutoImplicit :=
      match cstate.scopes.head? with
      | some sc => sc.opts.getBool `autoImplicit true
      | none => true
    let cmdAutoImplicit := effectiveAutoImplicitForCmd cmdScopeAutoImplicit cmdStx

    if !elaboratedExample && !handledFastPrint then
      let overlapsAutoImplicitTarget :=
        if disableAutoImplicitRanges.isEmpty || isAutoImplicitScopeMutator cmdStx then
          false
        else
          match cmdStx.getPos?, cmdStx.getTailPos? with
          | some pStart, some pEnd =>
            let cStart := inputCtx.fileMap.toPosition pStart
            let cEnd := inputCtx.fileMap.toPosition pEnd
            disableAutoImplicitRanges.any fun (tStartL, tStartC, tEndL, tEndC) =>
              posSpanOverlaps cStart.line cStart.column cEnd.line cEnd.column tStartL tStartC tEndL tEndC
          | _, _ => false
      let shouldDisableAutoImplicit := overlapsAutoImplicitTarget && cmdAutoImplicit
      let origAutoImplicitScopes :=
        if shouldDisableAutoImplicit then
          cstate.scopes.map fun sc => autoImplicitOptVal sc.opts
        else
          []
      let mut effectiveCmdStx := cmdStx
      if shouldDisableAutoImplicit then
        effectiveCmdStx := stripAutoImplicitTrueIn cmdStx
        cstate := {
          cstate with
          scopes :=
            match cstate.scopes with
            | sc :: rest => { sc with opts := sc.opts.setBool `autoImplicit false } :: rest
            | [] => []
        }
      match ← (((Elab.Command.elabCommandTopLevel effectiveCmdStx).run cmdCtx).run cstate).toBaseIO with
      | .ok (_, nextState) =>
        if nextState.messages.hasErrors then
          cmdHadError := true
        allMessages := allMessages ++ nextState.messages
        cstate := { nextState with messages := {} }
      | .error ex =>
        cmdHadError := true
        let msgStr ← ex.toMessageData.toString
        let errPos :=
          match ex.getRef.getPos? with
          | some p => inputCtx.fileMap.toPosition p
          | none =>
            match cmdStx.getPos? with
            | some p => inputCtx.fileMap.toPosition p
            | none => { line := 1, column := 0 }
        let errMsg : Message := {
          fileName := inputCtx.fileName
          pos := errPos
          data := MessageData.ofFormat msgStr
          severity := .error
        }
        allMessages := allMessages.add errMsg
      if shouldDisableAutoImplicit then
        cstate := {
          cstate with
          scopes := restoreAutoImplicitScopes origAutoImplicitScopes cstate.scopes
        }

    -- Record every constant newly added to the elaborated Environment by this command
    -- (zero intermediate `.toList` allocation via `PersistentHashMap.foldl`)
    let (seen', added', cmdNewConsts) :=
      cstate.env.constants.map₂.foldl (init := (seenConsts, addedConsts, (#[] : Array Name))) fun (sc, ac, cc) n _ =>
        if sc.contains n then (sc, ac, cc)
        else (sc.insert n, ac.push n, cc.push n)
    seenConsts := seen'
    addedConsts := added'
    for cn in cmdNewConsts do
      autoImplicitByConst := autoImplicitByConst.insert cn cmdAutoImplicit

    -- Track explicit source `theorem`/`example` commands (excluding uninvoked `macro` definitions)
    -- for the permanent source-declaration coverage invariant
    if !cmdHadError then
      let isMacroDef :=
        syntaxContainsKind cmdStx `Lean.Parser.Command.macro ||
        syntaxContainsKind cmdStx `Lean.Parser.Command.macro_rules
      let isSourceThm :=
        elaboratedExample ||
        (!isMacroDef && syntaxContainsKind cmdStx `Lean.Parser.Command.theorem)
      if isSourceThm then
        let line :=
          match cmdStx.getPos? with
          | some p => (inputCtx.fileMap.toPosition p).line
          | none => 0
        let label := if elaboratedExample then "example" else "theorem"
        sourceThmCmds := sourceThmCmds.push (line, label, cmdNewConsts)

    -- Guard against macros that programmatically enable `debug.skipKernelTC`
    let (macroSkip, cleanState) := sanitizeScopesNoSkipKernelTC cstate
    if macroSkip then
      skipBypass := true
      cstate := cleanState

  return {
    commandState := { cstate with messages := allMessages }
    addedConsts := addedConsts
    sourceThmCmds := sourceThmCmds
    exampleNames := exampleNames
    kernelTCBypass := skipBypass
    kernelTCBypassLines := skipLines
    evalSkippedCount := evalSkipped
    metaExecBlocked := metaBlocked
    autoImplicitByConst := autoImplicitByConst
  }

private def detectAutoImplicitVars
    (input : String)
    (inputCtx : Parser.InputContext)
    (parserState : Parser.ModuleParserState)
    (baseEnv : Environment)
    (headerMsgs : MessageLog)
    (normalEnv : Environment)
    (targetDecls : Array (Name × ConstantInfo))
    (allowMetaExec : Bool := false)
    (declAutoImplicit : Std.HashMap Name Bool := {})
    : IO (Std.HashMap Name (Array String)) := do
  -- Collect suspicious implicit binders only for target declarations elaborated with autoImplicit enabled
  let mut suspByDecl : Std.HashMap Name (Std.HashSet String) := {}
  let mut declRanges : Array (Name × Nat × Nat × Nat × Nat) := #[]
  let mut posRanges : Array (Nat × Nat × Nat × Nat) := #[]
  for (n, ci) in targetDecls do
    if declAutoImplicit.getD n true then
      let susp := collectSuspiciousImplicitBinders ci.type
      if !susp.isEmpty then
        suspByDecl := suspByDecl.insert n susp
        if let some rng := declRangeExt.find? normalEnv n then
          declRanges := declRanges.push
            (n, rng.range.pos.line, rng.range.pos.column, rng.range.endPos.line, rng.range.endPos.column)
          posRanges := posRanges.push
            (rng.range.pos.line, rng.range.pos.column, rng.range.endPos.line, rng.range.endPos.column)
  if posRanges.isEmpty then
    return {}
  -- Only disable `autoImplicit` on target theorem/example commands so earlier `inductive`/`structure`/
  -- `def` declarations keep elaborating cleanly and never cascade into false `Unknown identifier` errors.
  let s2 ← processCommandsAudited
    input inputCtx parserState (Elab.Command.mkState baseEnv headerMsgs Options.empty)
    (captureExamples := false)
    (allowMetaExec := allowMetaExec)
    (disableAutoImplicitRanges := posRanges)
  let mut out : Std.HashMap Name (Array String) := {}
  for m in s2.commandState.messages.toList do
    if m.severity == .error then
      let txt ← m.data.toString
      if let some ident := extractAutoImplicitIdent txt then
        let errL := m.pos.line
        let errC := m.pos.column
        for (n, startL, startC, endL, endC) in declRanges do
          let afterStart := errL > startL || (errL == startL && errC >= startC)
          let beforeEnd := errL < endL || (errL == endL && errC <= endC)
          if afterStart && beforeEnd then
            if (suspByDecl.getD n {}).contains ident then
              let cur := out.getD n #[]
              if !cur.contains ident then
                out := out.insert n (cur.push ident)
  return out

private def headerCacheKey (header : Syntax) : String :=
  stripWs header.prettyPrint.pretty

private def headerIsStdlibCacheable (header : Syntax) : Bool :=
  let key := headerCacheKey header
  if key.isEmpty then
    true
  else
    let lines := key.splitOn "\n"
    lines.all fun rawLine =>
      let ln := stripWs rawLine
      if ln.isEmpty || ln.startsWith "--" then true
      else
        let toks := (ln.splitOn " ").filter (fun s => !s.isEmpty)
        match toks.findIdx? (· == "import") with
        | some idx =>
          match toks[idx + 1]? with
          | some modStr => isStdModule [] modStr.toName
          | none => false
        | none => false

private def extractSingleFileWithCache
    (target : String)
    (declFilter : Option String)
    (extraRoots : List Name)
    (envCache : Std.HashMap String Environment)
    (reEnableInit : IO Unit := pure ())
    (allowMetaExec : Bool := false)
    (sourceOverride : Option String := none)
    : IO (ProbeOutput × Option Environment × Std.HashMap String Environment) := do
  let rawInput ←
    match sourceOverride with
    | some src => pure src
    | none =>
      let path : System.FilePath := ⟨target⟩
      if !(← path.pathExists) then
        return ({
          schemaVersion := "0.2"
          leanVersion := Lean.versionString
          mode := "file"
          target := target
          ok := false
          error := some s!"File not found: {target}"
          declarations := #[]
        }, none, envCache)
      IO.FS.readFile path
  let input := if rawInput.startsWith "\uFEFF" then (rawInput.drop 1).toString else rawInput
  let inputCtx := Parser.mkInputContext input target
  let (header, parserState, headerMsgs) ← Parser.parseHeader inputCtx
  if headerMsgs.hasErrors then
    return ({
      schemaVersion := "0.2"
      leanVersion := Lean.versionString
      mode := "file"
      target := target
      ok := false
      error := some "Lean elaboration failed with errors"
      declarations := #[]
    }, none, envCache)
  let hKey := headerCacheKey header
  let canCache := headerIsStdlibCacheable header
  let (baseEnv, headerMsgs, nextEnvCache) ←
    match (if canCache then envCache.get? hKey else none) with
    | some cachedEnv =>
      pure (cachedEnv, headerMsgs, envCache)
    | none =>
      reEnableInit
      let (loadedEnv, hMsgs) ← Elab.processHeader header Options.empty headerMsgs inputCtx
      let cache' :=
        if canCache && !hMsgs.hasErrors && envCache.size < 8 then
          envCache.insert hKey loadedEnv
        else
          envCache
      pure (loadedEnv, hMsgs, cache')
  if headerMsgs.hasErrors then
    return ({
      schemaVersion := "0.2"
      leanVersion := Lean.versionString
      mode := "file"
      target := target
      ok := false
      error := some "Lean elaboration failed with errors"
      declarations := #[]
    }, none, nextEnvCache)
  let baseEnv := baseEnv.setMainModule `LeanFaithTarget
  let s1 ← processCommandsAudited
    input inputCtx parserState (Elab.Command.mkState baseEnv headerMsgs Options.empty) (captureExamples := true) (allowMetaExec := allowMetaExec)
  if s1.commandState.messages.hasErrors then
    let mut errMsg := "Lean elaboration failed with errors"
    if s1.kernelTCBypass then
      errMsg := "Kernel TC bypass (`debug.skipKernelTC`) detected and blocked; elaboration failed under kernel type checking"
    return ({
      schemaVersion := "0.2"
      leanVersion := Lean.versionString
      mode := "file"
      target := target
      ok := false
      error := some errMsg
      declarations := #[]
      kernelTCBypass := s1.kernelTCBypass
      kernelTCBypassLines := s1.kernelTCBypassLines
      evalSkippedCount := s1.evalSkippedCount
      metaExecBlocked := s1.metaExecBlocked
    }, none, nextEnvCache)
  let env := s1.commandState.env
  let candidates := s1.addedConsts.filterMap fun n =>
    (env.find? n).map fun ci => (n, ci)
  let (selected, excluded) ← selectTargetDecls env true declFilter candidates s1.exampleNames
  let mut missedSource : Array String := #[]
  if declFilter.isNone then
    let selectedSet : Std.HashSet Name := selected.foldl (init := {}) fun acc (n, _) => acc.insert n
    let nonPropExampleNames : Std.HashSet String :=
      excluded.foldl (init := {}) fun acc ex =>
        if ex.reason == "non_prop_example" then acc.insert ex.name else acc
    for ex in excluded do
      if ex.hasDeclRange && ex.kind == "theorem" &&
         ex.reason != "structure_projection" && ex.reason != "typeclass_instance" then
        missedSource := missedSource.push s!"{ex.name} (excluded: {ex.reason})"
    for (line, label, cmdConsts) in s1.sourceThmCmds do
      let coveredBySelected := cmdConsts.any fun cn => selectedSet.contains cn
      let isNonPropEx :=
        label == "example" &&
        cmdConsts.any fun cn => nonPropExampleNames.contains (displayNameForDecl cn)
      if !coveredBySelected && !isNonPropEx then
        missedSource := missedSource.push s!"L{line}: {label} elaborated without entering audit list"
  let autoImpMap ← detectAutoImplicitVars input inputCtx parserState baseEnv headerMsgs env selected allowMetaExec s1.autoImplicitByConst
  let (irs, fileDefs) ← runExtraction env extraRoots true selected s1.addedConsts autoImpMap s1.exampleNames
  return ({
    schemaVersion := "0.2"
    leanVersion := Lean.versionString
    mode := "file"
    target := target
    ok := true
    error := none
    declarations := irs
    definitions := fileDefs
    excludedConstants := excluded
    missedSourceDecls := missedSource
    kernelTCBypass := s1.kernelTCBypass
    kernelTCBypassLines := s1.kernelTCBypassLines
    evalSkippedCount := s1.evalSkippedCount
    metaExecBlocked := s1.metaExecBlocked
  }, some env, nextEnvCache)

private def extractSingleFile
    (target : String)
    (declFilter : Option String)
    (extraRoots : List Name)
    (allowMetaExec : Bool := false) : IO ProbeOutput := do
  let (out, _, _) ← extractSingleFileWithCache target declFilter extraRoots {} (pure ()) allowMetaExec
  return out

private structure SnippetExecOut where
  ok : Bool
  returncode : Int
  stdout : String
  stderr : String
  cacheHit : Bool := false
  deriving ToJson

private def formatMessageLog (msgs : MessageLog) : IO (Bool × String × String) := do
  let mut outLines : Array String := #[]
  let mut errLines : Array String := #[]
  let mut hasErr := false
  for m in msgs.toList do
    let txt ← m.data.toString
    match m.severity with
    | .error =>
      hasErr := true
      errLines := errLines.push s!"{m.fileName}:{m.pos.line}:{m.pos.column}: error: {txt}"
    | .warning =>
      outLines := outLines.push s!"{m.fileName}:{m.pos.line}:{m.pos.column}: warning: {txt}"
    | .information =>
      outLines := outLines.push txt
  return (hasErr, String.intercalate "\n" outLines.toList, String.intercalate "\n" errLines.toList)

private def runProbeOnEnv
    (fileEnv : Environment)
    (code : String)
    (fileName : String := "<lean-faith-probe>")
    (cacheHit : Bool := true) : IO SnippetExecOut := do
  let inputCtx := Parser.mkInputContext code fileName
  let initState := Elab.Command.mkState fileEnv {} Options.empty
  let res ← processCommandsAudited code inputCtx {} initState (captureExamples := false) (fastPrintAxioms := true)
  let (hasErr, outStr, errStr) ← formatMessageLog res.commandState.messages
  return {
    ok := !hasErr
    returncode := if hasErr then 1 else 0
    stdout := outStr
    stderr := errStr
    cacheHit := cacheHit
  }

private def runSnippetWithEnvCache
    (code : String)
    (envCache : Std.HashMap String Environment)
    (fileName : String := "<lean-faith-snippet>")
    (reEnableInit : IO Unit := pure ())
    (allowMetaExec : Bool := false)
    : IO (SnippetExecOut × Std.HashMap String Environment) := do
  let inputCtx := Parser.mkInputContext code fileName
  let (header, parserState, headerMsgs) ← Parser.parseHeader inputCtx
  if headerMsgs.hasErrors then
    let (_, outStr, errStr) ← formatMessageLog headerMsgs
    return ({ ok := false, returncode := 1, stdout := outStr, stderr := errStr, cacheHit := false }, envCache)
  let hKey := headerCacheKey header
  let canCache := headerIsStdlibCacheable header
  let (baseEnv, headerMsgs, nextEnvCache, hit) ←
    match (if canCache then envCache.get? hKey else none) with
    | some cachedEnv =>
      pure (cachedEnv, headerMsgs, envCache, true)
    | none =>
      reEnableInit
      let (loadedEnv, hMsgs) ← Elab.processHeader header Options.empty headerMsgs inputCtx
      let cache' :=
        if canCache && !hMsgs.hasErrors && envCache.size < 8 then
          envCache.insert hKey loadedEnv
        else
          envCache
      pure (loadedEnv, hMsgs, cache', false)
  if headerMsgs.hasErrors then
    let (_, outStr, errStr) ← formatMessageLog headerMsgs
    return ({ ok := false, returncode := 1, stdout := outStr, stderr := errStr, cacheHit := hit }, nextEnvCache)
  let baseEnv := baseEnv.setMainModule `LeanFaithTarget
  let res ← processCommandsAudited
    code inputCtx parserState (Elab.Command.mkState baseEnv headerMsgs Options.empty) (captureExamples := false) (allowMetaExec := allowMetaExec) (fastPrintAxioms := true)
  let (hasErr, outStr, errStr) ← formatMessageLog res.commandState.messages
  return ({
    ok := !hasErr
    returncode := if hasErr then 1 else 0
    stdout := outStr
    stderr := errStr
    cacheHit := hit
  }, nextEnvCache)

private def lookupFileEnv (cache : Array (String × Environment)) (key : String) : Option Environment :=
  if key.isEmpty then none
  else
    match cache.find? (fun p => p.1 == key) with
    | some (_, env) => some env
    | none => none

private def insertFileEnv (cache : Array (String × Environment)) (key : String) (env : Environment)
    : Array (String × Environment) :=
  if key.isEmpty then cache
  else
    let filtered := cache.filter (fun p => p.1 != key)
    let trimmed := if filtered.size >= 12 then filtered.extract 1 filtered.size else filtered
    trimmed.push (key, env)

private def parseOptStrField (j : Json) (k : String) : Option String :=
  match j.getObjVal? k with
  | .ok (.str s) => if s.isEmpty then none else some s
  | _ => none

private def parseExtraRootsField (j : Json) : List Name :=
  match j.getObjVal? "extraStdlib" with
  | .ok (.arr xs) =>
    xs.toList.filterMap fun v =>
      match v with
      | .str s => let t := stripWs s; if t.isEmpty then none else some t.toName
      | _ => none
  | _ => []

private def parseBoolField (j : Json) (k : String) (defaultVal : Bool := false) : Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => b
  | _ => defaultVal

private def taggedFileKey (fileKey : String) (allowMetaExec : Bool) : String :=
  if fileKey.isEmpty then ""
  else if allowMetaExec then fileKey ++ "|meta=1"
  else fileKey ++ "|meta=0"

private def writeProtoFrame
    (protoOut : IO.FS.Stream)
    (sessionToken : String)
    (reqId : String)
    (payload : Json) : IO Unit := do
  let body := payload.compress
  let byteLen := body.utf8ByteSize
  protoOut.putStr s!"\n__LF_FRAME__:{sessionToken}:{reqId}:{byteLen}:{body}\n"
  protoOut.flush

private structure VerifyNegationOut where
  ok : Bool
  status : String
  reasonCode : String := ""
  detail : String := ""
  leanVersion : String := ""
  targetFullName : String := ""
  targetUniverses : Array String := #[]
  candidateName : String := ""
  candidateUniverses : Array String := #[]
  targetTypePretty : String := ""
  goalPretty : String := ""
  candidateTypePretty : String := ""
  targetTypeRaw : String := ""
  goalTypeRaw : String := ""
  candidateTypeRaw : String := ""
  imports : Array String := #[]
  axioms : Array String := #[]
  axiomsComplete : Bool := false
  defeq : Bool := false
  closed : Bool := false
  acyclic : Bool := false
  replayOk : Bool := false
  usesForbiddenDecl : Bool := false
  hasSkipKernelTC : Bool := false
  metaExecBlocked : Array String := #[]
  tcbSignals : Array String := #[]
  targetDeps : Array String := #[]
  candidateDeps : Array String := #[]
  witnessCheckStatus : String := ""
  witnessCheckDetail : String := ""
  loadedSourceDigest : String := ""
  loadedSourceLen : Nat := 0
  cacheHit : Bool := false
  stdout : String := ""
  stderr : String := ""
  deriving ToJson

private def resolveExactTarget (env : Environment) (targetStr : String) : Except String (Name × ConstantInfo) := do
  let tStr := stripWs targetStr
  if tStr.isEmpty then
    throw "target_not_found"
  let targetName := tStr.toName
  if let some ci := env.find? targetName then
    return (targetName, ci)
  let mut matchesFound : Array (Name × ConstantInfo) := #[]
  for (n, ci) in env.constants.map₂.toList do
    if isPrivateName n && privateToUserName n == targetName then
      matchesFound := matchesFound.push (n, ci)
  if matchesFound.size == 1 then
    return matchesFound[0]!
  else if matchesFound.size > 1 then
    throw "target_ambiguous"
  else
    throw "target_not_found"

private def collectDepsAndAxiomsStrict
    (env : Environment)
    (root : Name)
    (targetName : Name) : (Array String × Bool × Bool × Array String) := Id.run do
  let mut visited : Std.HashSet Name := {}
  let mut stack : Array Name := #[root]
  let mut axiomsSet : Std.HashSet String := {}
  let mut depsSet : Std.HashSet String := {}
  let mut missingConst := false
  let mut usesTarget := false
  while !stack.isEmpty do
    let curr := stack.back!
    stack := stack.pop
    if visited.contains curr then
      continue
    visited := visited.insert curr
    if curr != root then
      depsSet := depsSet.insert curr.toString
      if curr == targetName then
        usesTarget := true
    match env.find? curr with
    | none =>
      missingConst := true
    | some cinfo =>
      match cinfo with
      | .axiomInfo _ =>
        axiomsSet := axiomsSet.insert curr.toString
      | _ => pure ()
      for c in cinfo.type.getUsedConstants do
        if !visited.contains c then stack := stack.push c
      if let some v := cinfo.value? (allowOpaque := true) then
        for c in v.getUsedConstants do
          if !visited.contains c then stack := stack.push c
  let axioms := axiomsSet.toArray.qsort (· < ·)
  let deps := depsSet.toArray.qsort (· < ·)
  return (axioms, !missingConst, usesTarget, deps)

private def ppRawExprStr (e : Expr) : MetaM String := do
  withOptions (fun o => o.setBool `pp.all true) (ppExprStr e)

private def isForbiddenAddedDecl (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | none => false
  | some ci =>
    match ci with
    | .axiomInfo _ | .opaqueInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ => true
    | .defnInfo _ | .thmInfo _ => ci.isUnsafe || isExtern env n
    | .quotInfo _ => true

private def isSafeCandidateConst (ci : ConstantInfo) : Bool :=
  match ci with
  | .thmInfo _ => !ci.isUnsafe
  | .defnInfo _ => !ci.isUnsafe
  | _ => false

private def formatTcbArray (tcb : TcbSignals) : Array String := Id.run do
  let mut out : Array String := #[]
  for s in tcb.implementedByDecls do out := out.push s!"implemented_by:{s}"
  for s in tcb.csimpDecls do out := out.push s!"csimp:{s}"
  for s in tcb.localExternDecls do out := out.push s!"extern:{s}"
  for s in tcb.unsafeDecls do out := out.push s!"unsafe:{s}"
  for s in tcb.csimpSmuggledAxioms do out := out.push s!"csimp_axiom:{s}"
  return out

private def runMetaInEnv {α : Type} (env : Environment) (x : MetaM α) : IO α := do
  let coreCtx : Core.Context := {
    fileName := "<lean-faith-verify>"
    fileMap := FileMap.ofString ""
    options := Options.empty.setBool `debug.skipKernelTC false
  }
  let coreState : Core.State := { env := env }
  let (res, _) ← (x.run').toIO coreCtx coreState
  return res

private def verifyNegationOnEnv
    (fileEnv : Environment)
    (targetStr : String)
    (code : String)
    (candNameOpt : Option String := none)
    (witnessCheckNameOpt : Option String := none)
    (allowMetaExec : Bool := false)
    (cacheHit : Bool := true) : IO VerifyNegationOut := do
  let importNames := fileEnv.header.moduleNames.map (·.toString)
  let baseFail (status : String) (reason : String) (detail : String) : VerifyNegationOut := {
    ok := status != "error"
    status := status
    reasonCode := reason
    detail := detail
    leanVersion := Lean.versionString
    imports := importNames
    cacheHit := cacheHit
  }

  let (targetName, targetInfo) ←
    match resolveExactTarget fileEnv targetStr with
    | .ok p => pure p
    | .error reason =>
      return baseFail "incomplete" reason s!"Target declaration '{targetStr}' could not be uniquely resolved ({reason})."

  let targetUnivs := targetInfo.levelParams.toArray.map (·.toString)
  let targetDisp := displayNameForDecl targetName
  let targetType := targetInfo.type
  let (isPropTarget, targetPretty, goalPretty, targetRaw, goalRaw, targetDeps) ←
    runMetaInEnv fileEnv do
      let isP ← isProp targetType
      let tPretty ← ppExprStr targetType
      let goalExpr := mkApp (mkConst ``Not) targetType
      let gPretty ← ppExprStr goalExpr
      let tRaw ← ppRawExprStr targetType
      let gRaw ← ppRawExprStr goalExpr
      let (_, _, _, tDeps) := collectDepsAndAxiomsStrict fileEnv targetName Name.anonymous
      return (isP, tPretty, gPretty, tRaw, gRaw, tDeps)

  if !isPropTarget then
    return {
      ok := true
      status := "incomplete"
      reasonCode := "target_not_prop"
      detail := s!"Target declaration '{targetDisp}' does not have a Prop type."
      leanVersion := Lean.versionString
      targetFullName := targetDisp
      targetUniverses := targetUnivs
      targetTypePretty := targetPretty
      goalPretty := goalPretty
      targetTypeRaw := targetRaw
      goalTypeRaw := goalRaw
      imports := importNames
      targetDeps := targetDeps
      cacheHit := cacheHit
    }

  let inputCtx := Parser.mkInputContext code "<lean-faith-verify>"
  let opts := Options.empty.setBool `debug.skipKernelTC false
  let initState := Elab.Command.mkState fileEnv {} opts
  let res ← processCommandsAudited code inputCtx {} initState (captureExamples := false) (allowMetaExec := allowMetaExec) (fastPrintAxioms := true)
  let (hasErr, outStr, errStr) ← formatMessageLog res.commandState.messages
  let newEnv := res.commandState.env

  if res.kernelTCBypass then
    return {
      ok := true
      status := "rejected"
      reasonCode := "skip_kernel_tc"
      detail := "Candidate attempted to enable debug.skipKernelTC."
      leanVersion := Lean.versionString
      targetFullName := targetDisp
      targetUniverses := targetUnivs
      targetTypePretty := targetPretty
      goalPretty := goalPretty
      targetTypeRaw := targetRaw
      goalTypeRaw := goalRaw
      imports := importNames
      hasSkipKernelTC := true
      targetDeps := targetDeps
      cacheHit := cacheHit
      stdout := outStr
      stderr := errStr
    }

  if !res.metaExecBlocked.isEmpty then
    return {
      ok := true
      status := "rejected"
      reasonCode := "meta_exec_blocked"
      detail := "Candidate contained blocked metaprogramming commands."
      leanVersion := Lean.versionString
      targetFullName := targetDisp
      targetUniverses := targetUnivs
      targetTypePretty := targetPretty
      goalPretty := goalPretty
      targetTypeRaw := targetRaw
      goalTypeRaw := goalRaw
      imports := importNames
      metaExecBlocked := res.metaExecBlocked
      targetDeps := targetDeps
      cacheHit := cacheHit
      stdout := outStr
      stderr := errStr
    }

  let mut forbiddenFound : Array String := #[]
  for cn in res.addedConsts do
    if isForbiddenAddedDecl newEnv cn then
      forbiddenFound := forbiddenFound.push cn.toString
  let usesForbidden := !forbiddenFound.isEmpty

  -- Resolve candidate declaration strictly among NEWLY added constants
  let candNameRes : Except String (Name × ConstantInfo) :=
    match candNameOpt with
    | some cname =>
      let cn := (stripWs cname).toName
      if (fileEnv.find? cn).isSome then
        throw "candidate_not_new"
      else
        match newEnv.find? cn with
        | some ci => pure (cn, ci)
        | none => throw "candidate_missing"
    | none =>
      let newThms := res.addedConsts.filterMap fun n =>
        if (fileEnv.find? n).isSome then none
        else
          match newEnv.find? n with
          | some ci =>
            match ci with
            | .thmInfo _ => some (n, ci)
            | _ => none
          | none => none
      if newThms.size == 1 then pure newThms[0]!
      else if newThms.size > 1 then throw "candidate_ambiguous"
      else throw "candidate_missing"

  let (candName, candInfo) ←
    match candNameRes with
    | .ok p => pure p
    | .error reason =>
      let finalReason :=
        if usesForbidden then "forbidden_decl_kind"
        else if hasErr then "elab_error"
        else reason
      let detail :=
        if usesForbidden then s!"Candidate introduced forbidden declarations: {String.intercalate ", " forbiddenFound.toList}"
        else if hasErr then s!"Candidate elaboration failed: {(errStr.take 400)}"
        else s!"Candidate declaration resolution failed ({reason})."
      return {
        ok := true
        status := "rejected"
        reasonCode := finalReason
        detail := detail
        leanVersion := Lean.versionString
        targetFullName := targetDisp
        targetUniverses := targetUnivs
        targetTypePretty := targetPretty
        goalPretty := goalPretty
        targetTypeRaw := targetRaw
        goalTypeRaw := goalRaw
        imports := importNames
        usesForbiddenDecl := usesForbidden
        targetDeps := targetDeps
        cacheHit := cacheHit
        stdout := outStr
        stderr := errStr
      }

  let candSafeKind := isSafeCandidateConst candInfo
  let candLevels := candInfo.levelParams
  let candUnivs := candLevels.toArray.map (·.toString)
  let candType := candInfo.type
  let candVal? : Option Expr :=
    match candInfo with
    | .thmInfo v => some v.value
    | .defnInfo v => some v.value
    | _ => none
  let hasVal := candVal?.isSome
  let hasTypeMVar := candType.hasExprMVar || candType.hasLevelMVar || candType.hasFVar || candType.hasLooseBVars
  let hasValMVar :=
    match candVal? with
    | some v => v.hasExprMVar || v.hasLevelMVar || v.hasFVar || v.hasLooseBVars
    | none => true
  let closed := hasVal && !hasTypeMVar && !hasValMVar

  let (candPretty, candRaw, defeqOk, replayTargetType, tcbArr, builtInAxiomsOpt) ←
    runMetaInEnv newEnv do
      let cPretty ← ppExprStr candType
      let cRaw ← ppRawExprStr candType
      let expectedBase := mkApp (mkConst ``Not) targetType
      let (isEq, replayTy) ←
        if targetInfo.levelParams.length == candLevels.length then
          let instTarget := expectedBase.instantiateLevelParams targetInfo.levelParams (candLevels.map Level.param)
          let eq ← withTransparency .default (isDefEq candType instTarget)
          pure (eq, instTarget)
        else if !targetInfo.levelParams.isEmpty then
          let freshLvls ← targetInfo.levelParams.mapM fun _ => mkFreshLevelMVar
          let instTarget := expectedBase.instantiateLevelParams targetInfo.levelParams freshLvls
          let eq ← withTransparency .default (isDefEq candType instTarget)
          let instTy ← instantiateMVars instTarget
          let fullyClosed := !instTy.hasLevelMVar && !instTy.hasExprMVar
          pure (eq && fullyClosed, instTy)
        else
          let eq ← withTransparency .default (isDefEq candType expectedBase)
          pure (eq, expectedBase)
      let tcb ← collectTcbSignalsM newEnv [] candName
      let axOpt ←
        try
          let xs ← collectAxioms candName
          pure (some (xs.map (·.toString)))
        catch _ =>
          pure none
      return (cPretty, cRaw, isEq, replayTy, formatTcbArray tcb, axOpt)

  let (walkAxioms, walkComplete, usesTarget, candDeps) := collectDepsAndAxiomsStrict newEnv candName targetName
  let acyclic := !usesTarget
  let mut mergedAxiomsSet : Std.HashSet String := {}
  for ax in walkAxioms do mergedAxiomsSet := mergedAxiomsSet.insert ax
  let builtinOk :=
    match builtInAxiomsOpt with
    | some _ => true
    | none => false
  if let some xs := builtInAxiomsOpt then
    for ax in xs do mergedAxiomsSet := mergedAxiomsSet.insert ax
  let axioms := mergedAxiomsSet.toArray.qsort (· < ·)
  let axiomsComplete := walkComplete && builtinOk

  let hasSorry := axioms.contains "sorryAx"
  let disallowedAxioms := axioms.filter fun ax => !strictFoundationalAxioms.contains ax
  let axiomsAllowed := disallowedAxioms.isEmpty

  let (replayOk, replayErr) ←
    if !closed || !defeqOk || !candSafeKind || replayTargetType.hasLevelMVar || replayTargetType.hasExprMVar then
      pure (false, "")
    else
      match candVal? with
      | none => pure (false, "missing proof value")
      | some v =>
        let replayDecl := Declaration.thmDecl {
          name := `_lf_kernel_replay
          levelParams := candLevels
          type := replayTargetType
          value := v
        }
        match newEnv.addDeclCore 0 0 replayDecl none true with
        | .ok _ => pure (true, "")
        | .error ex => do
          let msg ← (ex.toMessageData Options.empty).toString
          pure (false, msg)

  let mut witnessStatus := ""
  let mut witnessDetail := ""
  if let some wcNameStr := witnessCheckNameOpt then
    let wcName := (stripWs wcNameStr).toName
    match newEnv.find? wcName with
    | none =>
      witnessStatus := "rejected"
      witnessDetail := s!"Witness check theorem '{wcNameStr}' missing."
    | some wcInfo =>
      if (fileEnv.find? wcName).isSome || !isSafeCandidateConst wcInfo then
        witnessStatus := "rejected"
        witnessDetail := s!"Witness check theorem '{wcNameStr}' is invalid."
      else
        let (wcAxioms, wcComplete, wcUsesTarget, _) := collectDepsAndAxiomsStrict newEnv wcName targetName
        let wcDisallowed := wcAxioms.filter fun ax => !strictFoundationalAxioms.contains ax
        let wcClosed :=
          match (match wcInfo with | .thmInfo v => some v.value | .defnInfo v => some v.value | _ => none) with
          | some wv => !wcInfo.type.hasExprMVar && !wcInfo.type.hasLevelMVar && !wcInfo.type.hasFVar &&
                       !wv.hasExprMVar && !wv.hasLevelMVar && !wv.hasFVar &&
                       !wcInfo.type.hasLooseBVars && !wv.hasLooseBVars
          | none => false
        if wcClosed && wcComplete && !wcUsesTarget && wcDisallowed.isEmpty && !hasErr then
          witnessStatus := "verified"
          witnessDetail := "Concrete witness assignment and premises verified in Lean kernel."
        else
          witnessStatus := "rejected"
          witnessDetail := s!"Witness check failed (closed={wcClosed}, axiomsComplete={wcComplete}, acyclic={!wcUsesTarget}, disallowed={wcDisallowed})."

  let (status, reasonCode, detail) :=
    if usesForbidden || !candSafeKind then
      ("rejected", "forbidden_decl_kind", s!"Candidate introduced or used forbidden declaration kind: {String.intercalate ", " forbiddenFound.toList}")
    else if !tcbArr.isEmpty then
      ("rejected", "tcb_signal", s!"Candidate depends on disallowed TCB mechanisms: {String.intercalate ", " tcbArr.toList}")
    else if !acyclic then
      ("rejected", "cyclic_target_dep", s!"Candidate transitively depends on target declaration '{targetDisp}'.")
    else if !axiomsComplete then
      ("incomplete", "axiom_collection_failed", "Transitive axiom collection was incomplete or failed.")
    else if hasSorry then
      ("rejected", "sorry_axiom", "Candidate proof depends on sorryAx.")
    else if !axiomsAllowed then
      ("rejected", "forbidden_axiom", s!"Candidate proof uses disallowed axioms: {String.intercalate ", " disallowedAxioms.toList}")
    else if !closed then
      ("rejected", "has_mvar", "Candidate proof term or type is not closed or contains unsolved metavariables.")
    else if !defeqOk then
      ("rejected", "type_mismatch", s!"Candidate type '{candPretty}' is not definitionally equal to expected negation '{goalPretty}'.")
    else if hasErr then
      ("rejected", "elab_error", s!"Candidate elaboration reported errors: {(errStr.take 400)}")
    else if !replayOk then
      ("rejected", "replay_failed", s!"Independent Lean kernel replay failed: {replayErr}")
    else
      ("verified", "", s!"Verified negation of '{targetDisp}' in Lean kernel (defeq, closed, acyclic, replay ok, pure axioms).")

  return {
    ok := true
    status := status
    reasonCode := reasonCode
    detail := detail
    leanVersion := Lean.versionString
    targetFullName := targetDisp
    targetUniverses := targetUnivs
    candidateName := candName.toString
    candidateUniverses := candUnivs
    targetTypePretty := targetPretty
    goalPretty := goalPretty
    candidateTypePretty := candPretty
    targetTypeRaw := targetRaw
    goalTypeRaw := goalRaw
    candidateTypeRaw := candRaw
    imports := importNames
    axioms := axioms
    axiomsComplete := axiomsComplete
    defeq := defeqOk
    closed := closed
    acyclic := acyclic
    replayOk := replayOk
    usesForbiddenDecl := usesForbidden
    hasSkipKernelTC := false
    tcbSignals := tcbArr
    targetDeps := targetDeps
    candidateDeps := candDeps
    witnessCheckStatus := witnessStatus
    witnessCheckDetail := witnessDetail
    cacheHit := cacheHit
    stdout := outStr
    stderr := errStr
  }

private def runWorkerLoop (reEnableInit : IO Unit := pure ()) : IO UInt32 := do
  let protoIn ← IO.getStdin
  let protoOut ← IO.getStdout
  let mut sessionToken : String := ""
  let mut envCache : Std.HashMap String Environment := {}
  let mut fileEnvCache : Array (String × Environment) := #[]
  while true do
    let line ← protoIn.getLine
    if line.isEmpty then
      break
    let trimmed := stripWs line
    if trimmed.isEmpty then
      continue
    let mut reqId : String := "0"
    let respJson : Json ←
      try
        match Json.parse trimmed with
        | .error err =>
          pure (Json.mkObj [("ok", toJson false), ("error", toJson s!"Invalid JSON: {err}")])
        | .ok req =>
          reqId := (parseOptStrField req "id").getD "0"
          let op := (parseOptStrField req "op").getD ""
          if op == "hello" then
            let tok := (parseOptStrField req "token").getD ""
            if sessionToken.isEmpty && !tok.isEmpty then
              sessionToken := tok
              pure (Json.mkObj [("ok", toJson true), ("leanVersion", toJson Lean.versionString)])
            else
              pure (Json.mkObj [("ok", toJson false), ("error", toJson "Invalid or duplicate hello")])
          else if op == "quit" then
            writeProtoFrame protoOut sessionToken reqId (Json.mkObj [("ok", toJson true)])
            return 0
          else if op == "ping" then
            pure (Json.mkObj [("ok", toJson true), ("leanVersion", toJson Lean.versionString)])
          else if op == "extract" then
            let target := (parseOptStrField req "file").getD ""
            let fileKey := (parseOptStrField req "fileKey").getD ""
            let declFilter := parseOptStrField req "decl"
            let extraRoots := parseExtraRootsField req
            let allowMeta := parseBoolField req "allowMetaExec" false
            let effKey := taggedFileKey fileKey allowMeta
            let (out, envOpt, nextEnvCache) ← withIsolatedIO do
              extractSingleFileWithCache target declFilter extraRoots envCache reEnableInit allowMeta
            envCache := nextEnvCache
            if let some fenv := envOpt then
              fileEnvCache := insertFileEnv fileEnvCache effKey fenv
            pure (toJson out)
          else if op == "batch" then
            let declFilter := parseOptStrField req "decl"
            let extraRoots := parseExtraRootsField req
            let allowMeta := parseBoolField req "allowMetaExec" false
            let mut results : Array ProbeOutput := #[]
            match req.getObjVal? "files" with
            | .ok (.arr items) =>
              for item in items do
                let target := (parseOptStrField item "file").getD ""
                let fileKey := (parseOptStrField item "fileKey").getD ""
                let effKey := taggedFileKey fileKey allowMeta
                let (out, envOpt, nextEnvCache) ← withIsolatedIO do
                  extractSingleFileWithCache target declFilter extraRoots envCache reEnableInit allowMeta
                envCache := nextEnvCache
                if let some fenv := envOpt then
                  fileEnvCache := insertFileEnv fileEnvCache effKey fenv
                results := results.push out
            | _ => pure ()
            let batchOut : BatchProbeOutput := {
              schemaVersion := "0.2"
              leanVersion := Lean.versionString
              mode := "batch"
              files := results
            }
            pure (toJson batchOut)
          else if op == "probe" then
            let target := (parseOptStrField req "file").getD ""
            let fileKey := (parseOptStrField req "fileKey").getD ""
            let code := (parseOptStrField req "code").getD ""
            let allowMeta := parseBoolField req "allowMetaExec" false
            let effKey := taggedFileKey fileKey allowMeta
            match lookupFileEnv fileEnvCache effKey with
            | some fenv =>
              let res ← withIsolatedIO do
                runProbeOnEnv fenv code "<lean-faith-probe>" true
              pure (toJson res)
            | none =>
              let (out, envOpt, nextEnvCache) ← withIsolatedIO do
                extractSingleFileWithCache target none [] envCache reEnableInit allowMeta
              envCache := nextEnvCache
              match envOpt with
              | some fenv =>
                fileEnvCache := insertFileEnv fileEnvCache effKey fenv
                let res ← withIsolatedIO do
                  runProbeOnEnv fenv code "<lean-faith-probe>" false
                pure (toJson res)
              | none =>
                let errMsg := out.error.getD "Failed to elaborate target file for probe"
                let res : SnippetExecOut := {
                  ok := false
                  returncode := 1
                  stdout := ""
                  stderr := s!"<lean-faith-probe>:1:0: error: {errMsg}"
                  cacheHit := false
                }
                pure (toJson res)
          else if op == "verify_negation" then
            let targetFile := (parseOptStrField req "file").getD ""
            let targetDecl := (parseOptStrField req "target").getD ""
            let code := (parseOptStrField req "code").getD ""
            let candName := parseOptStrField req "candidateName"
            let witnessCheckName := parseOptStrField req "witnessCheckName"
            let allowMeta := parseBoolField req "allowMetaExec" false
            let srcOpt := parseOptStrField req "sourceContent"
            let expDigOpt := parseOptStrField req "expectedSourceDigest"
            match (srcOpt, expDigOpt) with
            | (some srcContent, some expDig) =>
              if expDig.isEmpty then
                let res : VerifyNegationOut := {
                  ok := false
                  status := "incomplete"
                  reasonCode := "missing_source_snapshot"
                  detail := "verify_negation requires non-empty expectedSourceDigest."
                  leanVersion := Lean.versionString
                }
                pure (toJson res)
              else
                let srcLen := srcContent.toUTF8.size
                let effKey := taggedFileKey s!"{targetFile}|{expDig}" allowMeta
                match lookupFileEnv fileEnvCache effKey with
                | some fenv =>
                  let res ← withIsolatedIO do
                    verifyNegationOnEnv fenv targetDecl code candName witnessCheckName allowMeta true
                  pure (toJson { res with loadedSourceDigest := expDig, loadedSourceLen := srcLen })
                | none =>
                  let (out, envOpt, nextEnvCache) ← withIsolatedIO do
                    extractSingleFileWithCache targetFile none [] envCache reEnableInit allowMeta (some srcContent)
                  envCache := nextEnvCache
                  match envOpt with
                  | some fenv =>
                    if !out.kernelTCBypass && out.metaExecBlocked.isEmpty then
                      fileEnvCache := insertFileEnv fileEnvCache effKey fenv
                    let res ← withIsolatedIO do
                      verifyNegationOnEnv fenv targetDecl code candName witnessCheckName allowMeta false
                    pure (toJson { res with loadedSourceDigest := expDig, loadedSourceLen := srcLen })
                  | none =>
                    let errMsg := out.error.getD "Failed to elaborate target file for negation verification"
                    let res : VerifyNegationOut := {
                      ok := false
                      status := "incomplete"
                      reasonCode := "file_elab_failed"
                      detail := errMsg
                      leanVersion := Lean.versionString
                      loadedSourceDigest := expDig
                      loadedSourceLen := srcLen
                      cacheHit := false
                    }
                    pure (toJson res)
            | _ =>
              let res : VerifyNegationOut := {
                ok := false
                status := "incomplete"
                reasonCode := "missing_source_snapshot"
                detail := "verify_negation requires immutable sourceContent and expectedSourceDigest."
                leanVersion := Lean.versionString
              }
              pure (toJson res)
          else if op == "snippet" then
            let code := (parseOptStrField req "code").getD ""
            let allowMeta := parseBoolField req "allowMetaExec" false
            let (res, nextEnvCache) ← withIsolatedIO do
              runSnippetWithEnvCache code envCache "<lean-faith-snippet>" reEnableInit allowMeta
            envCache := nextEnvCache
            pure (toJson res)
          else
            pure (Json.mkObj [("ok", toJson false), ("error", toJson s!"Unknown op: {op}")])
      catch e =>
        pure (Json.mkObj [("ok", toJson false), ("error", toJson (toString e))])
    writeProtoFrame protoOut sessionToken reqId respJson
  return 0

end LeanFaithProbe

open LeanFaithProbe in
def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let reEnableInit : IO Unit := unsafe enableInitializersExecution
  reEnableInit
  let protoOut ← IO.getStdout
  match parseArgs args with
  | .error msg =>
    emitJson {
      schemaVersion := "0.2"
      leanVersion := Lean.versionString
      mode := "unknown"
      target := ""
      ok := false
      error := some msg
      declarations := #[]
    }
    return 1
  | .ok cfg =>
    try
      if cfg.mode == "worker" then
        return (← runWorkerLoop reEnableInit)
      else if cfg.mode == "batch" then
        let mut results : Array ProbeOutput := #[]
        let mut envCache : Std.HashMap String Environment := {}
        for target in cfg.targets do
          let (res, _, nextCache) ← withIsolatedIO do
            extractSingleFileWithCache target cfg.declFilter cfg.extraRoots envCache reEnableInit cfg.allowMetaExec
          envCache := nextCache
          results := results.push res
        protoOut.putStrLn (toJson ({
          schemaVersion := "0.2"
          leanVersion := Lean.versionString
          mode := "batch"
          files := results
        } : BatchProbeOutput)).compress
        protoOut.flush
        return 0
      else if cfg.mode == "file" then
        let target := cfg.targets[0]!
        let res ← withIsolatedIO do
          extractSingleFile target cfg.declFilter cfg.extraRoots cfg.allowMetaExec
        protoOut.putStrLn (toJson res).compress
        protoOut.flush
        return if res.ok then 0 else 2
      else if cfg.mode == "verify-negation" then
        let reqPath := cfg.requestFile.getD ""
        let rawReq ← IO.FS.readFile reqPath
        match Json.parse rawReq with
        | .error err =>
          let res : VerifyNegationOut := {
            ok := false
            status := "error"
            reasonCode := "invalid_request_json"
            detail := s!"Invalid verify-negation request JSON: {err}"
            leanVersion := Lean.versionString
          }
          protoOut.putStrLn (toJson res).compress
          protoOut.flush
          return 1
        | .ok req =>
          let targetFile := (parseOptStrField req "file").getD ""
          let targetDecl := (parseOptStrField req "target").getD ""
          let code := (parseOptStrField req "code").getD ""
          let candName := parseOptStrField req "candidateName"
          let witnessCheckName := parseOptStrField req "witnessCheckName"
          let allowMeta := parseBoolField req "allowMetaExec" cfg.allowMetaExec
          let srcOpt := parseOptStrField req "sourceContent"
          let expDigOpt := parseOptStrField req "expectedSourceDigest"
          match (srcOpt, expDigOpt) with
          | (some srcContent, some expDig) =>
            if expDig.isEmpty then
              let res : VerifyNegationOut := {
                ok := false
                status := "incomplete"
                reasonCode := "missing_source_snapshot"
                detail := "verify-negation requires non-empty expectedSourceDigest."
                leanVersion := Lean.versionString
              }
              protoOut.putStrLn (toJson res).compress
              protoOut.flush
              return 0
            let srcLen := srcContent.toUTF8.size
            let (out, envOpt, _) ← withIsolatedIO do
              extractSingleFileWithCache targetFile none [] {} (pure ()) allowMeta (some srcContent)
            match envOpt with
            | some fenv =>
              let res ← withIsolatedIO do
                verifyNegationOnEnv fenv targetDecl code candName witnessCheckName allowMeta false
              protoOut.putStrLn (toJson { res with loadedSourceDigest := expDig, loadedSourceLen := srcLen }).compress
              protoOut.flush
              return 0
            | none =>
              let errMsg := out.error.getD "Failed to elaborate target file for negation verification"
              let res : VerifyNegationOut := {
                ok := false
                status := "incomplete"
                reasonCode := "file_elab_failed"
                detail := errMsg
                leanVersion := Lean.versionString
                loadedSourceDigest := expDig
                loadedSourceLen := srcLen
              }
              protoOut.putStrLn (toJson res).compress
              protoOut.flush
              return 0
          | _ =>
            let res : VerifyNegationOut := {
              ok := false
              status := "incomplete"
              reasonCode := "missing_source_snapshot"
              detail := "verify-negation requires immutable sourceContent and expectedSourceDigest."
              leanVersion := Lean.versionString
            }
            protoOut.putStrLn (toJson res).compress
            protoOut.flush
            return 0
      else if cfg.mode == "olean" then
        let target := cfg.targets[0]!
        let modName := target.toName
        let env ← importModules #[{ module := modName }] {}
        let some modIdx := env.getModuleIdx? modName
          | do
            emitJson {
              schemaVersion := "0.2"
              leanVersion := Lean.versionString
              mode := "olean"
              target := target
              ok := false
              error := some s!"Module not found in environment: {target}"
              declarations := #[]
            }
            return 1
        let mut candidates : Array (Name × ConstantInfo) := #[]
        let modData := env.header.moduleData[modIdx.toNat]!
        for n in modData.constNames do
          if let some ci := env.find? n then
            candidates := candidates.push (n, ci)
        let (selected, excluded) ← selectTargetDecls env false cfg.declFilter candidates {}
        let (irs, _) ← runExtraction env cfg.extraRoots false selected #[] {} {}
        emitJson {
          schemaVersion := "0.2"
          leanVersion := Lean.versionString
          mode := "olean"
          target := target
          ok := true
          error := none
          declarations := irs
          excludedConstants := excluded
        }
        return 0
      else
        emitJson {
          schemaVersion := "0.2"
          leanVersion := Lean.versionString
          mode := cfg.mode
          target := cfg.targets.getD 0 ""
          ok := false
          error := some s!"Unsupported mode: {cfg.mode}"
          declarations := #[]
        }
        return 1
    catch e =>
      emitJson {
        schemaVersion := "0.2"
        leanVersion := Lean.versionString
        mode := cfg.mode
        target := cfg.targets.getD 0 ""
        ok := false
        error := some (toString e)
        declarations := #[]
      }
      return 1

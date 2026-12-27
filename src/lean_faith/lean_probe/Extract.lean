import Lean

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
  shadowsStandard : Bool
  deriving ToJson

structure AstSignals where
  natSubExprs : Array String
  natSubSites : Array NatSubSignal
  divExprs : Array DivSignal
  unboundedSupInf : Array String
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
  usesSorry : Bool
  axiomsUsed : Array String
  docstring : Option String
  prettyType : String
  probeType : String
  probeTypeVerified : Bool := true
  levelParams : Array String := #[]
  explicitTypeExcerpt : String
  binders : Array BinderInfoIR
  conclusionPretty : String
  conclusionIsFalse : Bool
  conclusionIsNot : Bool
  localDefs : Array LocalDefIR
  astSignals : AstSignals
  deriving ToJson

structure ProbeOutput where
  schemaVersion : String
  leanVersion : String
  mode : String
  target : String
  ok : Bool
  error : Option String
  declarations : Array DeclIR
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

private def isLocalDecl (env : Environment) (extraRoots : List Name) (declName : Name) : Bool :=
  if declName.isInternal || declName.isInternalDetail then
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

private def explicitProbePpOpts (o : Options) : Options :=
  (((o.setBool `pp.match false).setBool `pp.explicit true).setBool `pp.numericTypes true).setBool
    `pp.coercions.types true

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

private def ppVerifiedProbeExprStr
    (e : Expr)
    (used : Std.HashSet String := {})
    (levelParams : List Name := []) : MetaM (String × Bool) := do
  let renamed := alphaRenameShadowed e used
  let s1 := (← withOptions probePpOpts (ppExpr renamed)).pretty
  if ← roundTripIsDefEq e s1 levelParams then
    return (s1, true)
  let s2 := (← withOptions explicitProbePpOpts (ppExpr renamed)).pretty
  if ← roundTripIsDefEq e s2 levelParams then
    return (s2, true)
  let s3 := (← withOptions (fun o => (o.setBool `pp.all true).setBool `pp.match false) (ppExpr renamed)).pretty
  if ← roundTripIsDefEq e s3 levelParams then
    return (s3, true)
  return (s1, false)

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
    : MetaM (Array (FVarId × BinderInfoIR × Expr) × Expr × String) := do
  match e with
  | .forallE name dom body bi =>
    let env ← getEnv
    let isP ← Meta.isProp dom
    let (domStr, _) ← ppVerifiedProbeExprStr dom used levelParams
    let enumCtors := if isP || bi.isInstImplicit then #[] else getNullaryEnumCtors env dom
    let (useName, used') :=
      if bi.isInstImplicit then
        (name, used)
      else if isP then
        if !name.isAnonymous && used.contains name.toString then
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
      peelForallsNotSafe instantiated (acc.push (fvar.fvarId!, info, dom)) used' levelParams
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
    else if s == "sSup" || s == "iSup" || s == "sInf" || s == "iInf" || s == "tsum" then
      if !st.seenSup.contains s then
        st := { st with
          unboundedSupInf := st.unboundedSupInf.push s
          seenSup := st.seenSup.insert s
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

private partial def collectLocalDefs
    (env : Environment)
    (extraRoots : List Name)
    (roots : Array Name)
    (maxDepth : Nat := 5)
    (maxDefs : Nat := 24)
    : MetaM (Array LocalDefIR × Array Expr) := do
  let mut visited : Std.HashSet Name := {}
  let mut queue : Array (Name × Nat) := roots.map fun r => (r, 0)
  let mut out : Array LocalDefIR := #[]
  let mut bodies : Array Expr := #[]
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
    let (kind, bodyExpr?, nextConsts) :=
      match cinfo with
      | .defnInfo v =>
        ("def", some v.value, v.type.getUsedConstants ++ v.value.getUsedConstants)
      | .inductInfo v =>
        ("inductive", none, v.type.getUsedConstants)
      | .opaqueInfo v =>
        ("opaque", some v.value, v.type.getUsedConstants)
      | .axiomInfo v =>
        ("axiom", none, v.type.getUsedConstants)
      | _ => ("other", none, #[])
    if kind == "def" || kind == "inductive" || kind == "opaque" || kind == "axiom" then
      let aliasName := s!"LocalDef_{out.size + 1}"
      let tyStr ← ppExprStr cinfo.type
      let bodyStr ← match bodyExpr? with
        | some b => ppExprStr b
        | none => pure "<inductive/axiom>"
      out := out.push {
        name := name.toString
        alias := aliasName
        kind := kind
        prettyType := tyStr
        prettyBody := bodyStr
        shadowsStandard := shadowsStandardName name
      }
      if let some b := bodyExpr? then
        bodies := bodies.push b
      for nc in nextConsts do
        if !visited.contains nc && isLocalDecl env extraRoots nc then
          queue := queue.push (nc, depth + 1)
  return (out, bodies)

private partial def collectAxiomsCached
    (env : Environment)
    (cache : Std.HashMap Name (Array String))
    (root : Name) : Array String × Std.HashMap Name (Array String) :=
  match cache.get? root with
  | some cached => (cached, cache)
  | none =>
    match env.find? root with
    | some (.axiomInfo _) =>
      let res := #[root.toString]
      (res, cache.insert root res)
    | some cinfo =>
      Id.run do
        let mut curCache := cache.insert root #[]
        let mut acc : Std.HashSet String := {}
        for c in cinfo.type.getUsedConstants do
          let (sub, c') := collectAxiomsCached env curCache c
          curCache := c'
          for ax in sub do
            acc := acc.insert ax
        if let some v := cinfo.value? (allowOpaque := true) then
          for c in v.getUsedConstants do
            let (sub, c') := collectAxiomsCached env curCache c
            curCache := c'
            for ax in sub do
              acc := acc.insert ax
        let res := acc.toArray.qsort (· < ·)
        (res, curCache.insert root res)
    | none => (#[], cache.insert root #[])

private def collectAxioms (env : Environment) (root : Name) : Array String :=
  (collectAxiomsCached env {} root).1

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

private partial def collectTcbSignals
    (env : Environment)
    (extraRoots : List Name)
    (axCache : Std.HashMap Name (Array String))
    (root : Name) : TcbSignals × Std.HashMap Name (Array String) := Id.run do
  let csimpMap := (Compiler.CSimp.ext.getState env).map
  let mut visited : Std.HashSet Name := {}
  let mut stack : Array Name := #[root]
  let mut implBy : Std.HashSet String := {}
  let mut csimpSet : Std.HashSet String := {}
  let mut externSet : Std.HashSet String := {}
  let mut unsafeSet : Std.HashSet String := {}
  let mut smuggled : Std.HashSet String := {}
  let mut cache := axCache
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
        implBy := implBy.insert s!"{curr} -> {impName}"
        let (impAxioms, c') := collectAxiomsCached env cache impName
        cache := c'
        for ax in impAxioms do
          if !strictFoundationalAxioms.contains ax then
            smuggled := smuggled.insert s!"{impName}: {ax}"
        if !visited.contains impName then
          stack := stack.push impName

    -- Check @[csimp] replacement rules (catches csimp + native_decide axiom smuggling)
    if let some entry := csimpMap.find? curr then
      let entryIsLocal :=
        currIsLocal || isLocalDecl env extraRoots entry.thmName || isLocalDecl env extraRoots entry.toDeclName
      if entryIsLocal then
        csimpSet := csimpSet.insert s!"{curr} -> {entry.toDeclName} (via {entry.thmName})"
        for targetDecl in #[entry.thmName, entry.toDeclName] do
          let (subAxioms, c') := collectAxiomsCached env cache targetDecl
          cache := c'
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

  return ({
    implementedByDecls := implBy.toArray.qsort (· < ·)
    csimpDecls := csimpSet.toArray.qsort (· < ·)
    localExternDecls := externSet.toArray.qsort (· < ·)
    unsafeDecls := unsafeSet.toArray.qsort (· < ·)
    csimpSmuggledAxioms := smuggled.toArray.qsort (· < ·)
  }, cache)

private def collectUniqueConstants (exprs : Array Expr) : Array String := Id.run do
  let mut seen : Std.HashSet String := {}
  for e in exprs do
    for c in e.getUsedConstants do
      if !c.isInternal && !c.isInternalDetail then
        seen := seen.insert c.toString
  return seen.toArray.qsort (· < ·)

private def inspectDeclaration
    (env : Environment)
    (extraRoots : List Name)
    (axCache : Std.HashMap Name (Array String))
    (name : Name)
    (cinfo : ConstantInfo)
    (autoImplicitVars : Array String := #[])
    : MetaM (DeclIR × Std.HashMap Name (Array String)) := do
  let kind := match cinfo with
    | .thmInfo _ => "theorem"
    | .defnInfo _ => "def"
    | .axiomInfo _ => "axiom"
    | _ => "other"
  let proofOpt := cinfo.value? (allowOpaque := true)
  let (axioms, axCache1) := collectAxiomsCached env axCache name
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
  let (localDefs, localBodies) ← collectLocalDefs env extraRoots cinfo.type.getUsedConstants
  let (tcb, axCache2) := collectTcbSignals env extraRoots axCache1 name
  let usedConsts := collectUniqueConstants (#[cinfo.type] ++ localBodies)
  let premiseExprs := bindersFull.filterMap fun (_, binfo, dom) =>
    if binfo.isProp then some dom else none
  let premiseConsts := collectUniqueConstants premiseExprs
  let mut scanSt : ScanState := {}
  scanSt ← scanExpr cinfo.type { fromLocalDef := false } scanSt
  for b in localBodies do
    scanSt ← scanExpr b { fromLocalDef := true } scanSt
  let binderIRs := bindersFull.map fun (_, b, _) => b
  return ({
    schemaVersion := "0.5"
    declName := name.toString
    kind := kind
    usesSorry := usesSorry
    axiomsUsed := axioms
    docstring := docOpt
    prettyType := prettyType
    probeType := probeType
    probeTypeVerified := probeTypeVerified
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
  }, axCache2)

private def isCompilerAuxThmName (name : Name) : Bool :=
  let s := shortNameOf name
  s == "sizeOf_spec" || s == "inj" || s == "injEq" || s == "noConfusion" ||
  s == "noConfusionType" || s == "eq_def" || s == "brecOn" || s == "below" ||
  s == "ibelow" || s == "congr_simp" || s == "congr_eq" || s.startsWith "eq_"

private def shouldIncludeDecl
    (env : Environment)
    (isFileMode : Bool)
    (declFilter : Option String)
    (name : Name)
    (cinfo : ConstantInfo)
    : Bool :=
  if name.isInternal || name.isInternalDetail then
    false
  else
    match declFilter with
    | some target =>
      name.toString == target || shortNameOf name == target
    | none =>
      match cinfo with
      | .thmInfo _ =>
        if isCompilerAuxThmName name then
          false
        else if isFileMode then
          (declRangeExt.find? env name).isSome
        else
          true
      | _ => false

private def runExtraction
    (env : Environment)
    (extraRoots : List Name)
    (targetDecls : Array (Name × ConstantInfo))
    (autoImpMap : Std.HashMap Name (Array String) := {})
    : IO (Array DeclIR) := do
  let coreCtx : Core.Context := {
    fileName := "<lean-faith-probe>"
    fileMap := default
    maxHeartbeats := 0
  }
  let coreState : Core.State := { env := env }
  let action : MetaM (Array DeclIR) := do
    let mut results : Array DeclIR := #[]
    let mut axCache : Std.HashMap Name (Array String) := {}
    for (n, ci) in targetDecls do
      let (ir, nextCache) ← inspectDeclaration env extraRoots axCache n ci (autoImpMap.getD n #[])
      axCache := nextCache
      results := results.push ir
    return results
  let (res, _) ← (action.run').toIO coreCtx coreState
  return res

structure CliArgs where
  mode : String := "file"
  targets : Array String := #[]
  declFilter : Option String := none
  extraRoots : List Name := []

private def parseArgs (args : List String) : Except String CliArgs := do
  let rec loop (xs : List String) (st : CliArgs) : Except String CliArgs :=
    match xs with
    | [] =>
      if st.targets.isEmpty then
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

private def detectAutoImplicitVars
    (input : String)
    (inputCtx : Parser.InputContext)
    (parserState : Parser.ModuleParserState)
    (baseEnv : Environment)
    (headerMsgs : MessageLog)
    (normalEnv : Environment)
    (targetDecls : Array (Name × ConstantInfo))
    : IO (Std.HashMap Name (Array String)) := do
  if !(targetDecls.any fun (_, ci) => exprHasImplicitBinder ci.type) then
    return {}
  -- Fast skip when the file explicitly disables autoImplicit globally without re-enabling it
  if (input.splitOn "set_option autoImplicit false").length > 1 &&
     (input.splitOn "set_option autoImplicit true").length <= 1 then
    return {}
  let optsNoAuto := Options.empty.setBool `autoImplicit false
  let s2 ← Elab.IO.processCommands
    inputCtx parserState (Elab.Command.mkState baseEnv headerMsgs optsNoAuto)
  let mut declRanges : Array (Name × Nat × Nat × Nat × Nat) := #[]
  for (n, _) in targetDecls do
    if let some rng := declRangeExt.find? normalEnv n then
      declRanges := declRanges.push
        (n, rng.range.pos.line, rng.range.pos.column, rng.range.endPos.line, rng.range.endPos.column)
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
            let cur := out.getD n #[]
            if !cur.contains ident then
              out := out.insert n (cur.push ident)
  return out

private def extractSingleFile
    (target : String)
    (declFilter : Option String)
    (extraRoots : List Name) : IO ProbeOutput := do
  let path : System.FilePath := ⟨target⟩
  if !(← path.pathExists) then
    return {
      schemaVersion := "0.2"
      leanVersion := Lean.versionString
      mode := "file"
      target := target
      ok := false
      error := some s!"File not found: {target}"
      declarations := #[]
    }
  let input ← IO.FS.readFile path
  let inputCtx := Parser.mkInputContext input target
  let (header, parserState, headerMsgs) ← Parser.parseHeader inputCtx
  let (baseEnv, headerMsgs) ← Elab.processHeader header Options.empty headerMsgs inputCtx
  if headerMsgs.hasErrors then
    return {
      schemaVersion := "0.2"
      leanVersion := Lean.versionString
      mode := "file"
      target := target
      ok := false
      error := some "Lean elaboration failed with errors"
      declarations := #[]
    }
  let baseEnv := baseEnv.setMainModule `LeanFaithTarget
  let s1 ← Elab.IO.processCommands
    inputCtx parserState (Elab.Command.mkState baseEnv headerMsgs Options.empty)
  if s1.commandState.messages.hasErrors then
    return {
      schemaVersion := "0.2"
      leanVersion := Lean.versionString
      mode := "file"
      target := target
      ok := false
      error := some "Lean elaboration failed with errors"
      declarations := #[]
    }
  let env := s1.commandState.env
  let mut targetDecls : Array (Name × ConstantInfo) := #[]
  for (n, ci) in env.constants.map₂.toList do
    if shouldIncludeDecl env true declFilter n ci then
      targetDecls := targetDecls.push (n, ci)
  targetDecls := targetDecls.qsort fun a b => a.1.toString < b.1.toString
  let autoImpMap ← detectAutoImplicitVars input inputCtx parserState baseEnv headerMsgs env targetDecls
  let irs ← runExtraction env extraRoots targetDecls autoImpMap
  return {
    schemaVersion := "0.2"
    leanVersion := Lean.versionString
    mode := "file"
    target := target
    ok := true
    error := none
    declarations := irs
  }

end LeanFaithProbe

open LeanFaithProbe in
def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  unsafe enableInitializersExecution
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
      if cfg.mode == "batch" then
        let mut results : Array ProbeOutput := #[]
        for target in cfg.targets do
          let res ← extractSingleFile target cfg.declFilter cfg.extraRoots
          results := results.push res
        emitBatchJson {
          schemaVersion := "0.2"
          leanVersion := Lean.versionString
          mode := "batch"
          files := results
        }
        return 0
      else if cfg.mode == "file" then
        let target := cfg.targets[0]!
        let res ← extractSingleFile target cfg.declFilter cfg.extraRoots
        emitJson res
        return if res.ok then 0 else 2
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
        let mut targetDecls : Array (Name × ConstantInfo) := #[]
        let modData := env.header.moduleData[modIdx.toNat]!
        for n in modData.constNames do
          if let some ci := env.find? n then
            if shouldIncludeDecl env false cfg.declFilter n ci then
              targetDecls := targetDecls.push (n, ci)
        targetDecls := targetDecls.qsort fun a b => a.1.toString < b.1.toString
        let irs ← runExtraction env cfg.extraRoots targetDecls
        emitJson {
          schemaVersion := "0.2"
          leanVersion := Lean.versionString
          mode := "olean"
          target := target
          ok := true
          error := none
          declarations := irs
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

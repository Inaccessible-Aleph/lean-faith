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
  deriving ToJson, Inhabited

structure NatSubSignal where
  lhsPretty : String
  rhsPretty : String
  exprPretty : String
  deriving ToJson

structure DivSignal where
  domainType : String
  denomPretty : String
  isNonzeroLiteral : Bool
  exprPretty : String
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
  hasNatOrderGuard : Bool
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
  deriving ToJson

structure DeclIR where
  schemaVersion : String
  declName : String
  kind : String
  usesSorry : Bool
  axiomsUsed : Array String
  docstring : Option String
  prettyType : String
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

private partial def peelForallsNotSafe
    (e : Expr)
    (acc : Array (FVarId × BinderInfoIR × Expr))
    : MetaM (Array (FVarId × BinderInfoIR × Expr) × Expr × String) := do
  match e with
  | .forallE name dom body bi =>
    let isP ← Meta.isProp dom
    let domStr ← ppExprStr dom
    let info : BinderInfoIR := {
      name := name.toString
      prettyType := domStr
      isProp := isP
      isInstance := bi.isInstImplicit
      binderKind := binderKindStr bi
    }
    Meta.withLocalDecl name bi dom fun fvar => do
      let instantiated := body.instantiate1 fvar
      peelForallsNotSafe instantiated (acc.push (fvar.fvarId!, info, dom))
  | _ =>
    let conclStr ← ppExprStr e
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

private partial def scanExpr (e : Expr) (st : ScanState) : MetaM ScanState := do
  let mut st := st
  let fn := e.getAppFn
  let args := e.getAppArgs
  match fn with
  | .const n _ =>
    let s := shortNameOf n
    if n == ``Nat.sub && args.size >= 2 then
      let p ← ppExprStr e
      if !st.seenNatSub.contains p then
        let lhsStr ← ppExprStr args[0]!
        let rhsStr ← ppExprStr args[1]!
        st := { st with
          natSubExprs := st.natSubExprs.push p
          natSubSites := st.natSubSites.push { lhsPretty := lhsStr, rhsPretty := rhsStr, exprPretty := p }
          seenNatSub := st.seenNatSub.insert p
        }
    else if n == ``HSub.hSub && args.size >= 6 then
      let alpha := args[0]!
      if alpha.isConstOf ``Nat then
        let p ← ppExprStr e
        if !st.seenNatSub.contains p then
          let lhsStr ← ppExprStr args[4]!
          let rhsStr ← ppExprStr args[5]!
          st := { st with
            natSubExprs := st.natSubExprs.push p
            natSubSites := st.natSubSites.push { lhsPretty := lhsStr, rhsPretty := rhsStr, exprPretty := p }
            seenNatSub := st.seenNatSub.insert p
          }
    else if n == ``HDiv.hDiv && args.size >= 6 then
      let alpha := args[0]!
      let denom := args[5]!
      let domStr ← ppExprStr alpha
      let denomStr ← ppExprStr denom
      let exprStr ← ppExprStr e
      if !st.seenDiv.contains exprStr then
        st := { st with
          divExprs := st.divExprs.push {
            domainType := domStr
            denomPretty := denomStr
            isNonzeroLiteral := isNonzeroNumericLiteral denom
            exprPretty := exprStr
          }
          seenDiv := st.seenDiv.insert exprStr
        }
    else if n == ``Div.div && args.size >= 4 then
      let alpha := args[0]!
      let denom := args[3]!
      let domStr ← ppExprStr alpha
      let denomStr ← ppExprStr denom
      let exprStr ← ppExprStr e
      if !st.seenDiv.contains exprStr then
        st := { st with
          divExprs := st.divExprs.push {
            domainType := domStr
            denomPretty := denomStr
            isNonzeroLiteral := isNonzeroNumericLiteral denom
            exprPretty := exprStr
          }
          seenDiv := st.seenDiv.insert exprStr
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

  match e with
  | .app f a =>
    st ← scanExpr f st
    st ← scanExpr a st
    return st
  | .lam name dom body bi =>
    st ← scanExpr dom st
    Meta.withLocalDecl name bi dom fun fvar =>
      scanExpr (body.instantiate1 fvar) st
  | .forallE name dom body bi =>
    st ← scanExpr dom st
    Meta.withLocalDecl name bi dom fun fvar =>
      scanExpr (body.instantiate1 fvar) st
  | .letE name ty val body _ =>
    st ← scanExpr ty st
    st ← scanExpr val st
    Meta.withLocalDecl name .default ty fun fvar =>
      scanExpr (body.instantiate1 fvar) st
  | .mdata _ inner => scanExpr inner st
  | .proj _ _ inner => scanExpr inner st
  | _ => return st

private def checkPremiseSignals (binders : Array (FVarId × BinderInfoIR × Expr))
    : Bool × Bool := Id.run do
  let mut hasSupBound := false
  let mut hasNatOrder := false
  for (_, binfo, dom) in binders do
    if binfo.isProp then
      let consts := dom.getUsedConstants
      for c in consts do
        let s := shortNameOf c
        if s == "BddAbove" || s == "BddBelow" || s == "Summable" ||
           s == "Finite" || s == "Fintype" then
          hasSupBound := true
        if c == ``LE.le || c == ``LT.lt || c == ``GE.ge || c == ``GT.gt || c == ``Ne then
          if dom.getUsedConstants.contains ``Nat then
            hasNatOrder := true
  return (hasSupBound, hasNatOrder)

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

private partial def collectAxioms (env : Environment) (root : Name) : Array String := Id.run do
  let mut visited : Std.HashSet Name := {}
  let mut stack : Array Name := #[root]
  let mut axioms : Std.HashSet String := {}
  while !stack.isEmpty do
    let curr := stack.back!
    stack := stack.pop
    if visited.contains curr then
      continue
    visited := visited.insert curr
    match env.find? curr with
    | some (.axiomInfo _) => axioms := axioms.insert curr.toString
    | some cinfo =>
      for c in cinfo.type.getUsedConstants do
        if !visited.contains c then stack := stack.push c
      if let some v := cinfo.value? (allowOpaque := true) then
        for c in v.getUsedConstants do
          if !visited.contains c then stack := stack.push c
    | none => pure ()
  return axioms.toArray.qsort (· < ·)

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
    (root : Name) : TcbSignals := Id.run do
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
        implBy := implBy.insert s!"{curr} -> {impName}"
        let impAxioms := collectAxioms env impName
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
          let subAxioms := collectAxioms env targetDecl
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

private def inspectDeclaration
    (env : Environment)
    (extraRoots : List Name)
    (name : Name)
    (cinfo : ConstantInfo)
    : MetaM DeclIR := do
  let kind := match cinfo with
    | .thmInfo _ => "theorem"
    | .defnInfo _ => "def"
    | .axiomInfo _ => "axiom"
    | _ => "other"
  let proofOpt := cinfo.value? (allowOpaque := true)
  let axioms := collectAxioms env name
  let usesSorry := axioms.contains "sorryAx"
  let untrusted := filterUntrustedAxioms axioms
  let docOpt ← findDocString? env name
  let prettyType ← ppExprStr cinfo.type
  let explicitExcerpt ← ppExplicitExcerpt cinfo.type
  let (bindersFull, concl, conclPretty) ← peelForallsNotSafe cinfo.type #[]
  let conclIsFalse := isFalseLikeConclusion concl
  let conclIsNot := isNotConclusion concl
  let conclIsNatNonneg := isNatNonnegConclusion concl
  let conclIsTaut := isSyntacticTautology concl
  let unusedType := detectUnusedTypeBinders bindersFull concl
  let unusedHyps := detectUnusedProofHyps env bindersFull proofOpt usesSorry
  let (hasSupBound, hasNatOrder) := checkPremiseSignals bindersFull
  let (localDefs, localBodies) ← collectLocalDefs env extraRoots cinfo.type.getUsedConstants
  let tcb := collectTcbSignals env extraRoots name
  let usedConsts := collectUniqueConstants (#[cinfo.type] ++ localBodies)
  let premiseExprs := bindersFull.filterMap fun (_, binfo, dom) =>
    if binfo.isProp then some dom else none
  let premiseConsts := collectUniqueConstants premiseExprs
  let mut scanSt : ScanState := {}
  scanSt ← scanExpr cinfo.type scanSt
  for b in localBodies do
    scanSt ← scanExpr b scanSt
  let binderIRs := bindersFull.map fun (_, b, _) => b
  return {
    schemaVersion := "0.4"
    declName := name.toString
    kind := kind
    usesSorry := usesSorry
    axiomsUsed := axioms
    docstring := docOpt
    prettyType := prettyType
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
      hasNatOrderGuard := hasNatOrder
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
    }
  }

private def shouldIncludeDecl (declFilter : Option String) (name : Name) (cinfo : ConstantInfo)
    : Bool :=
  if name.isInternal || name.isInternalDetail then
    false
  else
    match declFilter with
    | some target =>
      name.toString == target || shortNameOf name == target
    | none =>
      match cinfo with
      | .thmInfo _ => true
      | _ => false

private def runExtraction
    (env : Environment)
    (extraRoots : List Name)
    (targetDecls : Array (Name × ConstantInfo))
    : IO (Array DeclIR) := do
  let coreCtx : Core.Context := {
    fileName := "<lean-faith-probe>"
    fileMap := default
    maxHeartbeats := 0
  }
  let coreState : Core.State := { env := env }
  let action : MetaM (Array DeclIR) := do
    let mut results : Array DeclIR := #[]
    for (n, ci) in targetDecls do
      let ir ← inspectDeclaration env extraRoots n ci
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
  let envOpt ← Elab.runFrontend input Options.empty target `LeanFaithTarget
  match envOpt with
  | none =>
    return {
      schemaVersion := "0.2"
      leanVersion := Lean.versionString
      mode := "file"
      target := target
      ok := false
      error := some "Lean elaboration failed with errors"
      declarations := #[]
    }
  | some env =>
    let mut targetDecls : Array (Name × ConstantInfo) := #[]
    for (n, ci) in env.constants.map₂.toList do
      if shouldIncludeDecl declFilter n ci then
        targetDecls := targetDecls.push (n, ci)
    targetDecls := targetDecls.qsort fun a b => a.1.toString < b.1.toString
    let irs ← runExtraction env extraRoots targetDecls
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
            if shouldIncludeDecl cfg.declFilter n ci then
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

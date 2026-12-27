/-
  LeanFaithLinter.lean — Zero-Mathlib Native Lean 4 IDE Linter (v1.1.0)

  Drop this file into any Lean 4 project (`import LeanFaithLinter`) to get live
  VS Code Infoview squiggles for the core 0-token `lean-faith` static rules:
    - LSG001: Unguarded `Nat.sub` truncated subtraction in theorem statements
    - LSG002: Unguarded division (`HDiv.hDiv`) without nonzero denominator hint
    - LSG003/007/011-014: Guard-Aware junk-value operators (`sSup`, `sInf`, `tsum`,
      `tprod`, `deriv`, `fderiv`, `Real.log`, `Real.sqrt`, `Int.toNat`, `head!`, `get!`)
    - LSG009/010: Untrusted compiler axioms (`Lean.ofReduceBool`) & `@[csimp]`/`@[implemented_by]`
-/

import Lean

open Lean Elab Command Linter

namespace LeanFaith

register_option linter.leanFaith : Bool := {
  defValue := true
  descr := "Enable live lean-faith semantic specification linting in the IDE Infoview."
}

private def collectConstNames (e : Expr) : NameSet :=
  e.foldConsts {} fun n acc => acc.insert n

private def hasAnySuffix (consts : NameSet) (suffixes : List String) : List Name :=
  consts.toList.filter fun n =>
    let s := n.toString
    suffixes.any (fun suf => s == suf || s.endsWith ("." ++ suf))

private def hasGuardInPremises (e : Expr) (guardSuffixes : List String) : Bool :=
  let rec go : Expr → Bool
    | .forallE _ ty body _ =>
      let cs := collectConstNames ty
      if !(hasAnySuffix cs guardSuffixes).isEmpty then true
      else go body
    | _ => false
  go e

private def peelConclusion : Expr → Expr
  | .forallE _ _ body _ => peelConclusion body
  | e => e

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

private def checkTheoremType (stx : Syntax) (declName : Name) (ty : Expr) (val? : Option Expr) : CommandElabM Unit := do
  let consts := collectConstNames ty
  let concl := peelConclusion ty

  -- LSG008: Trivially true Nat non-negativity or syntactic tautology
  let cFn := concl.getAppFn
  let cArgs := concl.getAppArgs
  let isNatNonneg :=
    (cFn.isConstOf ``LE.le && cArgs.size >= 4 && cArgs[0]!.isConstOf ``Nat && isZeroNatExpr cArgs[2]!) ||
    (cFn.isConstOf ``GE.ge && cArgs.size >= 4 && cArgs[0]!.isConstOf ``Nat && isZeroNatExpr cArgs[3]!)
  if isNatNonneg then
    Linter.logLintIf linter.leanFaith stx
      m!"[lean-faith LSG008] `{declName}` concludes a trivially true `Nat` non-negativity inequality (`0 ≤ e`)."

  -- LSG009 / LSG010: Direct `native_decide` (`Lean.ofReduceBool`) or `@[csimp]`/`@[implemented_by]` in proof
  if let some val := val? then
    let env ← getEnv
    let valConsts := collectConstNames val
    if valConsts.contains ``Lean.ofReduceBool || valConsts.contains ``Lean.trustCompiler then
      Linter.logLintIf linter.leanFaith stx
        m!"[lean-faith LSG009] `{declName}` uses `native_decide` / compiler-trust axioms (`Lean.ofReduceBool`)."
    let csimpMap := (Compiler.CSimp.ext.getState env).map
    for c in valConsts do
      if (Compiler.getImplementedBy? env c).isSome || csimpMap.contains c then
        if env.constants.map₂.contains c then
          Linter.logLintIf linter.leanFaith stx
            m!"[lean-faith LSG010] `{declName}` depends on local `@[csimp]`/`@[implemented_by]` override `{c}`."
          break

  -- LSG001: Nat.sub / instSubNat without Nat order guard
  if !(hasAnySuffix consts ["Nat.sub", "instSubNat"]).isEmpty then
    let guarded := hasGuardInPremises ty ["LE.le", "LT.lt", "Nat.le", "Nat.lt", "Ne"]
    if !guarded then
      Linter.logLintIf linter.leanFaith stx
        m!"[lean-faith LSG001] `{declName}` uses truncated `Nat.sub` without an obvious order guard in premises."

  -- LSG002: Division without explicit nonzero/positivity guard
  if !(hasAnySuffix consts ["HDiv.hDiv", "Div.div", "Nat.div", "Int.ediv"]).isEmpty then
    let guarded := hasGuardInPremises ty ["Ne", "NeZero", "LT.lt", "GT.gt", "IsUnit", "Pos"]
    if !guarded then
      Linter.logLintIf linter.leanFaith stx
        m!"[lean-faith LSG002] `{declName}` uses totalised division (`x / 0 = 0`) without a `≠ 0` / `> 0` / `NeZero` premise."

  -- LSG003: sSup/sInf/tsum without boundedness/summability (exempt complete lattices)
  let supHits := hasAnySuffix consts ["sSup", "sInf", "iSup", "iInf", "tsum", "Real.sSup", "Real.sInf"]
  if !supHits.isEmpty then
    let isCompleteLat := !(hasAnySuffix consts ["ENNReal", "EReal", "WithTop", "WithBot"]).isEmpty
    let guarded := hasGuardInPremises ty ["BddAbove", "BddBelow", "Summable", "HasSum", "Finite", "Fintype", "IsCompact"]
    if !isCompleteLat && !guarded then
      Linter.logLintIf linter.leanFaith stx
        m!"[lean-faith LSG003] `{declName}` uses `sSup`/`sInf`/`tsum` without a boundedness or summability premise."

  -- LSG007: Real.log / Real.sqrt / Int.toNat / Nat.floor without sign/atTop guard
  let truncHits := hasAnySuffix consts ["Real.log", "Real.sqrt", "Int.toNat", "Nat.floor"]
  if !truncHits.isEmpty then
    let guarded := hasGuardInPremises ty ["LE.le", "LT.lt", "Pos", "NNReal", "PNat", "Nat.Prime", "Filter.atTop"]
    if !guarded then
      Linter.logLintIf linter.leanFaith stx
        m!"[lean-faith LSG007] `{declName}` uses a truncating/totalised operator (`Real.log`/`Real.sqrt`/`Int.toNat`/`Nat.floor`) without a domain sign guard."

  -- LSG011: deriv/fderiv without differentiability guard
  if !(hasAnySuffix consts ["deriv", "fderiv", "derivWithin", "fderivWithin"]).isEmpty then
    let guarded := hasGuardInPremises ty ["Differentiable", "DifferentiableAt", "DifferentiableOn", "HasDerivAt", "HasFDerivAt", "ContDiff"]
    if !guarded then
      Linter.logLintIf linter.leanFaith stx
        m!"[lean-faith LSG011] `{declName}` uses `deriv`/`fderiv` without a differentiability premise (returns 0 when non-differentiable)."

  -- LSG012: tprod without Multipliable/Finite guard
  if !(hasAnySuffix consts ["tprod"]).isEmpty then
    let guarded := hasGuardInPremises ty ["Multipliable", "HasProd", "Finite", "Fintype"]
    if !guarded then
      Linter.logLintIf linter.leanFaith stx
        m!"[lean-faith LSG012] `{declName}` uses infinite product `tprod` without `Multipliable`/finiteness guard (returns junk 1 when divergent)."

  -- LSG014: panicking bang getters
  if !(hasAnySuffix consts ["List.head!", "List.get!", "Array.get!", "Option.get!"]).isEmpty then
    let guarded := hasGuardInPremises ty ["Ne", "LT.lt", "Option.isSome"]
    if !guarded then
      Linter.logLintIf linter.leanFaith stx
        m!"[lean-faith LSG014] `{declName}` uses a bang getter (`head!`/`get!`) without a nonempty/bounds guard."

private partial def findDeclId (s : Syntax) : Option Syntax :=
  if s.getKind == `Lean.Parser.Command.declId then some s
  else s.getArgs.findSome? findDeclId

private def extractDeclNameFromStx (stx : Syntax) : CommandElabM (Option Name) := do
  -- Match `declaration` syntax (`declModifiers (theorem | lemma | ...)` -> `declId`)
  let some declId := findDeclId stx | return none
  let rawName := declId[0].getId
  if rawName.isAnonymous then return none
  let ns ← getCurrNamespace
  let env ← getEnv
  let full := ns ++ rawName
  if env.contains full then return some full
  if env.contains rawName then return some rawName
  return none

def leanFaithLinter : Linter where
  run stx := do
    unless linter.leanFaith.get (← getOptions) do
      return
    let some declName ← extractDeclNameFromStx stx | return
    let env ← getEnv
    if let some (.thmInfo thm) := env.find? declName then
      checkTheoremType stx declName thm.type (some thm.value)

initialize addLinter leanFaithLinter

end LeanFaith

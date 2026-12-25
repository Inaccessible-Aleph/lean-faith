---
name: lean-faith
description: Use BEFORE proving a newly drafted Lean 4 `theorem`/`lemma` (while it is still `:= by sorry`) and BEFORE opening a PR to verify that Lean 4 specifications are free from vacuous premises, provably false bounds, reachable `Nat.sub`/division-by-zero totalisation traps, shadowed local definitions, and statement weakening. Pairs with `lean-lsp-mcp` (use `lean-faith` to guard the specification; use `lean-lsp-mcp` to search for the proof).
---

# `lean-faith` Specification Guard Workflow

## When to Run

1. **Pre-Proof Gate (immediately after drafting `theorem ... := by sorry`)**:
   - Before spending compute proving a statement, call `audit_declaration` (or `uv run lean-faith audit <file> --decl <name>`).
   - Fix any `LSG201` (vacuous premises), `LSG202`/`LSG204` (provably false / Plausible counterexample), `LSG206` (reachable `Nat.sub` truncation or `div` by 0), `LSG010` (`@[csimp]`/`@[implemented_by]` TCB expansion), `LSG011`–`LSG014` (Mathlib Guard-Aware junk values), or `LSG008` (`Nat` non-negativity tautology) BEFORE writing proof tactics.
   - For multi-file projects, call `extract_spec_slice` to inspect the **Lean Compass asymmetric review cone** (theorem proof bodies pruned, priority local `def`/`structure` checklist + Blueprint node ID).
2. **Refactoring / Statement Editing Gate (`BEq+` & ShadowBench `SA-Pass`)**:
   - Whenever you rephrase or refactor an existing theorem signature, call `check_equivalence(candidate, original)` (or `check_equivalence(candidate, shadows=[...])` / `lean-faith equiv --shadow ...`) to confirm the kernel proves `EQUIVALENT` (never silently `WEAKER` or `SEPARATED`).
3. **Pre-PR Gate**:
   - Run `audit_project_diff(repo_path, "origin/main")` (or `lean-faith diff --base origin/main --with-axiom-audit --blueprint-out bp.json`) to check only newly added or modified declarations and verify axiom purity (`LSG009`/`LSG010` / `axiom-audit` / `lake comparator`).

## Pairing with `lean-lsp-mcp`

- `lean-faith` does **not** replace `lean-lsp-mcp`.
- Workflow loop:
  1. Draft statement stub (`:= by sorry`).
  2. Verify specification fidelity with `lean-faith` (`audit_declaration` / `check_vacuity_and_negation`).
  3. Once `lean-faith` reports clean (or warnings explicitly resolved), switch to `lean-lsp-mcp` to fill the proof.
  4. After completing the proof, run `lean-faith diff` to confirm no unused hypotheses (`LSG005`), no untrusted axioms (`LSG009`), and no accidental statement drift (`LSG207`).

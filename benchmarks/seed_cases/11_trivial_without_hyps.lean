/-- Seed Case 11: Conclusion holds trivially even when all Prop premises are stripped. -/
theorem trivial_without_hyps (n : Nat) (h : n > 5) : n + 1 = 1 + n := by
  omega

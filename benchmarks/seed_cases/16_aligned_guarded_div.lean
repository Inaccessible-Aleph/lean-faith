/-- Seed Case 16 (Aligned): Properly guarded division with explicit `a ≠ 0` premise. -/
theorem aligned_guarded_div (a : Nat) (h : a ≠ 0) : a / a = 1 := by
  exact Nat.div_self (Nat.pos_of_ne_zero h)

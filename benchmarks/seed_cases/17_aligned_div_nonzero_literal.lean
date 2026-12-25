/-- Seed Case 17 (Aligned): Division by nonzero constant literal `2` should not trigger LSG002. -/
theorem aligned_div_nonzero_literal (n : Nat) : n / 2 ≤ n := by
  omega

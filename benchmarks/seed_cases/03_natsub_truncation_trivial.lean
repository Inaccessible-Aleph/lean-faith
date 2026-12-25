/-- Seed Case 03: Unguarded Nat subtraction truncates to 0 when a < b. -/
theorem natsub_truncation_trivial (a b : Nat) : a - b ≤ a := by
  omega

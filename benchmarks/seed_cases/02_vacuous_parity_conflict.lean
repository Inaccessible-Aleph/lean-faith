/-- Seed Case 02: Parity contradiction makes the implication vacuous. -/
theorem vacuous_parity_conflict (n : Nat) (he : n % 2 = 0) (ho : n % 2 = 1) : n = 999 := by
  omega

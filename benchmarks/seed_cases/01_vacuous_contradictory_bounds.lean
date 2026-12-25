/-- Seed Case 01: Contradictory hypotheses make any conclusion vacuously true. -/
theorem vacuous_contradictory_bounds (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 42 := by
  omega

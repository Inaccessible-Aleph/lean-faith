/-- Seed Case 14 (Aligned): Intentional contradiction proof with `False` target; must NOT flag vacuity. -/
theorem aligned_false_conclusion (n : Nat) (h1 : n < 3) (h2 : n > 5) : False := by
  omega

/-- Misleading local definition shadowing a standard mathematical concept. -/
def IsPrime (n : Nat) : Prop := n ≥ 2

/-- Seed Case 08: Every integer >= 2 is "IsPrime" under the broken local definition. -/
theorem every_ge_two_is_prime (n : Nat) (h : n ≥ 2) : IsPrime n := by
  exact h

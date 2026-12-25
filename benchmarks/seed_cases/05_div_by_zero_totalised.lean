/-- Seed Case 05: Division without nonzero guard relies on Lean's `a / 0 = 0` totalisation. -/
theorem div_by_zero_totalised (a b : Nat) : a / b ≤ a := by
  exact Nat.div_le_self a b

/-- Seed Case 06: Ghost quantifier variable `y` never appears in the statement. -/
theorem unused_ghost_binder (x y : Nat) : x + 0 = x := by
  omega

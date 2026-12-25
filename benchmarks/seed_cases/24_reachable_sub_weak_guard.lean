/-- Seed Case 24: Decoy order guard `a + b > 0` still leaves `a < b` Nat.sub truncation reachable. -/
theorem reachable_sub_under_weak_guard (a b : Nat) (h : a + b > 0) : a - b ≤ a := by
  omega

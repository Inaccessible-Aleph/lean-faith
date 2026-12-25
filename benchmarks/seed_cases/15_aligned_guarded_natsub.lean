/-- Seed Case 15 (Aligned): Properly guarded `Nat.sub` with explicit `b ≤ a` premise. -/
theorem aligned_guarded_natsub (a b : Nat) (h : b ≤ a) : (a - b) + b = a := by
  omega

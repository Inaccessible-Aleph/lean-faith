/-- Seed Case 26 (Aligned): Guarded Nat.sub under tight premise `b + 1 ≤ a` (truncation unreachable). -/
theorem aligned_strict_sub_guard (a b : Nat) (h : b + 1 ≤ a) : a - b ≥ 1 := by
  omega

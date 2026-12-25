/-- Seed Case 25 (Aligned): Every hypothesis is strictly needed (ablation must NOT trigger). -/
theorem aligned_three_essential_hyps (a b c : Nat) (ha : a ≥ 1) (hb : b ≥ 2) (hc : c ≥ 3) :
    a + b + c ≥ 6 := by
  omega

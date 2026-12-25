/-- Seed Case 23: Decoy hypothesis `hc` is proved redundant via leave-one-out premise ablation. -/
theorem decoy_redundant_premise (a b c : Nat) (ha : a > 0) (hb : b > 0) (hc : c > 100) :
    a + b > 1 := by
  omega

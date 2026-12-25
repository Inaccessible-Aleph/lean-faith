/-- Seed Case 13 (Aligned): Genuine negation theorem; must NOT trigger vacuity false positive. -/
theorem aligned_negation_theorem (n : Nat) : ¬ (n < n) := by
  omega

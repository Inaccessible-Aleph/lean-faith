/-- Seed Case 07: Hypothesis `h_big` is declared in the signature but completely ignored in the proof. -/
theorem unused_proof_hypothesis (n : Nat) (h_big : n > 100) : n + 0 = n :=
  Nat.add_zero n

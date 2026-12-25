/-- Non-shadowing local helper definition. -/
def SquareNat (n : Nat) : Nat := n * n

/-- Seed Case 20 (Aligned): Clean theorem using a non-shadowing project-local definition. -/
theorem aligned_square_pos (n : Nat) (h : n ≥ 2) : SquareNat n ≥ 4 := by
  unfold SquareNat
  have : n * n ≥ 2 * 2 := Nat.mul_le_mul h h
  omega

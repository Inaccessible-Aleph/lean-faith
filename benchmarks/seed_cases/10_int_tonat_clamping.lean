/-- Seed Case 10: `Int.toNat` clamps negative integers to 0 without a non-negativity guard. -/
theorem int_tonat_clamping (z : Int) : Int.toNat z ≥ 0 := by
  omega

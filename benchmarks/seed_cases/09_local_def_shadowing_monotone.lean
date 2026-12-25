/-- Misleading local definition checking only two points instead of all pairs. -/
def Monotone (f : Nat → Nat) : Prop := f 0 ≤ f 1

/-- Seed Case 09: Non-monotonic function satisfies shadowed local `Monotone`. -/
theorem broken_monotone_example : Monotone (fun n ↦ if n = 1 then 10 else 0) := by
  unfold Monotone
  decide

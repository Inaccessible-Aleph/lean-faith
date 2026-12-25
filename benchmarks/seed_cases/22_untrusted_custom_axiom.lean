/-- Untrusted custom axiom smuggling an unproved equality. -/
axiom bogus_axiom : 2 + 2 = 5

/-- Seed Case 22: Theorem transitively depends on custom non-standard axiom. -/
theorem untrusted_custom_axiom : 2 + 2 = 5 := bogus_axiom

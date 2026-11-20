import GeoLean.Semantics

example {n : ℕ} (q a b numerical radius θ : ℝ) (data : Fin n → ℝ)
    (offSupport : ∃ i, data i ≠ 0 ∧ data i ≠ 1) :
    ¬ GeoLean.Semantics.membership n q a b numerical radius θ data := by
  intro membership
  obtain ⟨i,notZero,notOne⟩ := offSupport
  exact (membership.1 i).elim notZero notOne

example (A : Prop) : A → A := by
  intro premise
  exact GeoLean.Semantics.cut A A (fun proof ↦ proof) premise

example (A C : Prop) (source : A → C) (replacement : A) : C :=
  GeoLean.Semantics.cut A C source replacement

#print axioms GeoLean.Semantics.membership_encode
#print axioms GeoLean.Semantics.cut

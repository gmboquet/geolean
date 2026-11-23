import GeoLean.Validation.AssemblageCalibratedConditioning

/-! Sharp posterior bounds on the positive-conditioning part of a
calibrated two-history likelihood. A zero-mass endpoint has no ratio. -/
namespace GeoLean.Validation.AssemblageObservation

open SharedSystematicConsistency (Band)

def LikelihoodPoint.targetPosterior? (point : LikelihoodPoint) : Option ℚ :=
  if 0 < point.conditioning then some (point.targetMass / point.conditioning) else none

private def posteriorHull : Option ℚ → Option ℚ → Option Band
  | some left, some right => some (min left right, max left right)
  | some only, none | none, some only => some (only, only)
  | none, none => none

def targetPosteriorBounds (left right : LikelihoodPoint) : Option Band :=
  posteriorHull left.targetPosterior? right.targetPosterior?

private theorem posteriorHull_encloses {left right : Option ℚ} {band : Band} {value : ℚ}
    (computed : posteriorHull left right = some band) (selected : left = some value ∨ right = some value) :
    band.1 ≤ value ∧ value ≤ band.2 := by
  cases left <;> cases right <;> simp only [posteriorHull, Option.some.injEq] at computed
  · contradiction
  · subst band
    simp at selected
    subst value
    exact ⟨le_rfl, le_rfl⟩
  · subst band
    simp at selected
    subst value
    exact ⟨le_rfl, le_rfl⟩
  · subst band
    simp only [Option.some.injEq] at selected
    rcases selected with rfl | rfl
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · exact ⟨min_le_right _ _, le_max_right _ _⟩

theorem targetPosteriorBounds_attained {left right : LikelihoodPoint} {band : Band}
    (computed : targetPosteriorBounds left right = some band) :
    (left.targetPosterior? = some band.1 ∨ right.targetPosterior? = some band.1) ∧
      (left.targetPosterior? = some band.2 ∨ right.targetPosterior? = some band.2) := by
  unfold targetPosteriorBounds at computed
  cases low : left.targetPosterior? with
  | none =>
    cases high : right.targetPosterior? with
    | none => simp [low, high, posteriorHull] at computed
    | some value =>
      simp only [low, high, posteriorHull, Option.some.injEq] at computed
      subst band
      exact ⟨Or.inr rfl, Or.inr rfl⟩
  | some leftValue =>
    cases high : right.targetPosterior? with
    | none =>
      simp only [low, high, posteriorHull, Option.some.injEq] at computed
      subst band
      exact ⟨Or.inl rfl, Or.inl rfl⟩
    | some rightValue =>
      simp only [low, high, posteriorHull, Option.some.injEq] at computed
      subst band
      rcases le_total leftValue rightValue with ordered | reversed
      · simp [min_eq_left ordered, max_eq_right ordered]
      · simp [min_eq_right reversed, max_eq_left reversed]

private theorem LikelihoodPoint.scaledBounds (point : LikelihoodPoint) (masses : 0 ≤ point.targetMass ∧
    0 ≤ point.alternativeMass) (band : Band)
    (known : ∀ value, point.targetPosterior? = some value → band.1 ≤ value ∧ value ≤ band.2) :
    band.1 * point.conditioning ≤ point.targetMass ∧ point.targetMass ≤ band.2 * point.conditioning := by
  by_cases positive : 0 < point.conditioning
  · have enclosed := known (point.targetMass / point.conditioning) (by simp [targetPosterior?, positive])
    exact ⟨(le_div_iff₀ positive).mp enclosed.1, (div_le_iff₀ positive).mp enclosed.2⟩
  · have zero : point.conditioning = 0 :=
      le_antisymm (le_of_not_gt positive) (add_nonneg masses.1 masses.2)
    have noTarget : point.targetMass = 0 := by
      unfold conditioning at zero
      linarith [masses.1, masses.2]
    simp [zero, noTarget]

private theorem blend_mono {firstLeft firstRight secondLeft secondRight weight : ℚ}
    (left : firstLeft ≤ secondLeft) (right : firstRight ≤ secondRight) (unit : 0 ≤ weight ∧ weight ≤ 1) :
    blend firstLeft firstRight weight ≤ blend secondLeft secondRight weight :=
  add_le_add (mul_le_mul_of_nonneg_left left (sub_nonneg.mpr unit.2))
    (mul_le_mul_of_nonneg_left right unit.1)

theorem LikelihoodPoint.interpolate_conditioning (left right : LikelihoodPoint) (weight : ℚ) :
    (left.interpolate right weight).conditioning = blend left.conditioning right.conditioning weight := by
  unfold interpolate conditioning blend
  ring

theorem targetPosteriorBounds_sound {left right : LikelihoodPoint} {band : Band} {weight : ℚ}
    (leftMasses : 0 ≤ left.targetMass ∧ 0 ≤ left.alternativeMass)
    (rightMasses : 0 ≤ right.targetMass ∧ 0 ≤ right.alternativeMass)
    (computed : targetPosteriorBounds left right = some band) (unit : 0 ≤ weight ∧ weight ≤ 1)
    (positive : 0 < (left.interpolate right weight).conditioning) :
    band.1 ≤ (left.interpolate right weight).targetMass / (left.interpolate right weight).conditioning ∧
      (left.interpolate right weight).targetMass / (left.interpolate right weight).conditioning ≤ band.2 := by
  have first := left.scaledBounds leftMasses band (fun _ selected => posteriorHull_encloses computed (.inl selected))
  have last := right.scaledBounds rightMasses band (fun _ selected => posteriorHull_encloses computed (.inr selected))
  have scale (factor : ℚ) : factor * blend left.conditioning right.conditioning weight =
      blend (factor * left.conditioning) (factor * right.conditioning) weight := by
    unfold blend
    ring
  constructor
  · apply (le_div_iff₀ positive).mpr
    rw [LikelihoodPoint.interpolate_conditioning, scale]
    exact blend_mono first.1 last.1 unit
  · apply (div_le_iff₀ positive).mpr
    rw [LikelihoodPoint.interpolate_conditioning, scale]
    exact blend_mono first.2 last.2 unit

#print axioms targetPosteriorBounds_attained
#print axioms LikelihoodPoint.interpolate_conditioning
#print axioms targetPosteriorBounds_sound

end GeoLean.Validation.AssemblageObservation

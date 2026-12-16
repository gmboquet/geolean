import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Measure enclosed by threshold-class depth budgets

On a unit measure support the fraction above the threshold is `wet`.
A split integral bounded by per-class ranges yields these inequalities for
`mean`. The theorems below formalize their interval reduction independently
of how any observation or model establishes the split integral.
-/

namespace GeoLean.Numerics.ThresholdSupportMeasure

/-- A lower bound on the mean implies a lower bound on the wet fraction. -/
theorem wetFractionLower (wet threshold upper mean meanLo : ℝ)
    (hWet : 0 ≤ wet) (hDen : threshold < upper) (hMean : meanLo ≤ mean)
    (hSplit : mean ≤ threshold * (1 - wet) + upper * wet) :
    max 0 ((meanLo - threshold) / (upper - threshold)) ≤ wet := by
  apply max_le hWet
  apply (div_le_iff₀ (sub_pos.mpr hDen)).2
  nlinarith only [hMean, hSplit]

/-- An upper bound on the mean implies an upper bound on the wet fraction. -/
theorem wetFractionUpper (wet threshold lower mean meanHi : ℝ)
    (hWet : wet ≤ 1) (hDen : lower < threshold) (hMean : mean ≤ meanHi)
    (hSplit : lower * (1 - wet) + threshold * wet ≤ mean) :
    wet ≤ min 1 ((meanHi - lower) / (threshold - lower)) := by
  apply le_min hWet
  apply (le_div_iff₀ (sub_pos.mpr hDen)).2
  nlinarith only [hMean, hSplit]

/-- Known wet and unknown footprint cells enclose any allocation of unknown area. -/
theorem classifiedArea (knownWet unknown allocation area : ℝ)
    (hArea : 0 ≤ area) (hAllocation : 0 ≤ allocation) (hUnknown : allocation ≤ unknown) :
    knownWet * area ≤ (knownWet + allocation) * area ∧
      (knownWet + allocation) * area ≤ (knownWet + unknown) * area := by
  constructor
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hAllocation) hArea
  · exact mul_le_mul_of_nonneg_right (add_le_add_left hUnknown _) hArea

open MeasureTheory

section FiniteSupport

variable {X : Type*} [MeasurableSpace X]

/-- The strict class on a measurable support. Equality is in the complement. -/
def strictSuperlevel (f : X → ℝ) (threshold : ℝ) : Set X :=
  {x | threshold < f x}

theorem measurableStrictSuperlevel {f : X → ℝ} (measured : Measurable f)
    (threshold : ℝ) : MeasurableSet (strictSuperlevel f threshold) :=
  measurableSet_lt measurable_const measured

/-- A finite support integral splits over the strict class and its complement.
The lower and upper pointwise bounds need only hold almost everywhere. -/
theorem strictSuperlevelIntegralBounds {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} {lower threshold upper : ℝ}
    (measured : Measurable f) (integrable : Integrable f μ)
    (boundedBelow : ∀ᵐ x ∂μ, lower ≤ f x)
    (boundedAbove : ∀ᵐ x ∂μ, f x ≤ upper) :
    let wet := μ.real (strictSuperlevel f threshold)
    let dry := μ.real Set.univ - wet
    lower * dry + threshold * wet ≤ (∫ x, f x ∂μ) ∧
      (∫ x, f x ∂μ) ≤ threshold * dry + upper * wet := by
  let wet := strictSuperlevel f threshold
  have measuredWet : MeasurableSet wet := measurableStrictSuperlevel measured threshold
  have wetField : IntegrableOn f wet μ := integrable.integrableOn
  have dryField : IntegrableOn f wetᶜ μ := integrable.integrableOn
  have wetLower : (∫ _ in wet, threshold ∂μ) ≤ ∫ x in wet, f x ∂μ := by
    apply setIntegral_mono_on (integrableOn_const) wetField measuredWet
    intro x hx
    exact (show threshold < f x from hx).le
  have wetUpper : (∫ x in wet, f x ∂μ) ≤ ∫ _ in wet, upper ∂μ :=
    setIntegral_mono_ae wetField (integrableOn_const) boundedAbove
  have dryLower : (∫ _ in wetᶜ, lower ∂μ) ≤ ∫ x in wetᶜ, f x ∂μ :=
    setIntegral_mono_ae (integrableOn_const) dryField boundedBelow
  have dryUpper : (∫ x in wetᶜ, f x ∂μ) ≤ ∫ _ in wetᶜ, threshold ∂μ := by
    apply setIntegral_mono_on dryField (integrableOn_const) measuredWet.compl
    intro x hx
    exact le_of_not_gt (show ¬ threshold < f x from hx)
  rw [setIntegral_const, smul_eq_mul] at wetLower wetUpper dryLower dryUpper
  change lower * (μ.real Set.univ - μ.real wet) + threshold * μ.real wet ≤ (∫ x, f x ∂μ) ∧
    (∫ x, f x ∂μ) ≤ threshold * (μ.real Set.univ - μ.real wet) + upper * μ.real wet
  rw [← measureReal_compl measuredWet, ← integral_add_compl measuredWet integrable]
  exact ⟨by nlinarith only [wetLower, dryLower], by nlinarith only [wetUpper, dryUpper]⟩

/-- Mean of the field under the same spatial measure used for the class. -/
noncomputable def supportMean (μ : Measure X) (f : X → ℝ) : ℝ :=
  (∫ x, f x ∂μ) / μ.real Set.univ

/-- Fraction of a finite support lying strictly above the threshold. -/
noncomputable def strictSuperlevelFraction (μ : Measure X) (f : X → ℝ)
    (threshold : ℝ) : ℝ :=
  μ.real (strictSuperlevel f threshold) / μ.real Set.univ

/-- The normalized split used by the scalar interval reduction. -/
theorem strictSuperlevelMeanBounds {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} {lower threshold upper : ℝ}
    (areaPositive : 0 < μ.real Set.univ)
    (measured : Measurable f) (integrable : Integrable f μ)
    (boundedBelow : ∀ᵐ x ∂μ, lower ≤ f x)
    (boundedAbove : ∀ᵐ x ∂μ, f x ≤ upper) :
    let wet := strictSuperlevelFraction μ f threshold
    lower * (1 - wet) + threshold * wet ≤ supportMean μ f ∧
      supportMean μ f ≤ threshold * (1 - wet) + upper * wet := by
  let area := μ.real Set.univ
  let wetArea := μ.real (strictSuperlevel f threshold)
  have bounds := strictSuperlevelIntegralBounds (μ := μ) (threshold := threshold)
    measured integrable boundedBelow boundedAbove
  change lower * (1 - wetArea / area) + threshold * (wetArea / area) ≤ (∫ x, f x ∂μ) / area ∧
    (∫ x, f x ∂μ) / area ≤ threshold * (1 - wetArea / area) + upper * (wetArea / area)
  have scale (a b : ℝ) :
      (a * (1 - wetArea / area) + b * (wetArea / area)) * area =
        a * (area - wetArea) + b * wetArea := by
    calc
      _ = a * (area - (wetArea / area) * area) + b * ((wetArea / area) * area) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ areaPositive.ne']
  constructor
  · rw [le_div_iff₀ areaPositive, scale]
    exact bounds.1
  · rw [div_le_iff₀ areaPositive, scale]
    exact bounds.2

/-- Two-sided class fraction bounds for the mixed case with positive denominators. -/
theorem strictSuperlevelFractionInterval {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} {lower threshold upper meanLo meanHi : ℝ}
    (areaPositive : 0 < μ.real Set.univ)
    (measured : Measurable f) (integrable : Integrable f μ)
    (boundedBelow : ∀ᵐ x ∂μ, lower ≤ f x)
    (boundedAbove : ∀ᵐ x ∂μ, f x ≤ upper)
    (mixedLow : lower < threshold) (mixedHigh : threshold < upper)
    (meanLower : meanLo ≤ supportMean μ f) (meanUpper : supportMean μ f ≤ meanHi) :
    let wet := strictSuperlevelFraction μ f threshold
    max 0 ((meanLo - threshold) / (upper - threshold)) ≤ wet ∧
      wet ≤ min 1 ((meanHi - lower) / (threshold - lower)) := by
  have split := strictSuperlevelMeanBounds (μ := μ) (threshold := threshold)
    areaPositive measured integrable boundedBelow boundedAbove
  have nonnegative : 0 ≤ strictSuperlevelFraction μ f threshold :=
    div_nonneg measureReal_nonneg areaPositive.le
  have atMostOne : strictSuperlevelFraction μ f threshold ≤ 1 := by
    unfold strictSuperlevelFraction
    apply (div_le_iff₀ areaPositive).2
    rw [one_mul]
    exact measureReal_mono (Set.subset_univ _)
  exact ⟨wetFractionLower _ _ _ _ _ nonnegative mixedHigh meanLower split.2,
    wetFractionUpper _ _ _ _ _ atMostOne mixedLow meanUpper split.1⟩

/-- An integral equal to the integral of an a.e. lower constant has no strictly
greater area at that constant or any higher threshold. -/
theorem strictSuperlevelNullOfIntegralEqLower {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} {lower threshold : ℝ}
    (integrable : Integrable f μ)
    (boundedBelow : ∀ᵐ x ∂μ, lower ≤ f x)
    (thresholdAboveLower : lower ≤ threshold)
    (integralEqLower : (∫ x, f x ∂μ) = lower * μ.real Set.univ) :
    μ (strictSuperlevel f threshold) = 0 := by
  have constant : Integrable (fun _ : X => lower) μ := integrable_const lower
  have excessIntegrable : Integrable (fun x => f x - lower) μ := integrable.sub constant
  have excessNonnegative : 0 ≤ᵐ[μ] (fun x => f x - lower) := by
    filter_upwards [boundedBelow] with x hx
    exact sub_nonneg.mpr hx
  have excessZero : (∫ x, (f x - lower) ∂μ) = 0 := by
    rw [integral_sub integrable constant, integralEqLower, integral_const, smul_eq_mul]
    ring
  have aeExcessZero := (integral_eq_zero_iff_of_nonneg_ae excessNonnegative excessIntegrable).mp excessZero
  have aeAtMost : ∀ᵐ x ∂μ, f x ≤ threshold := by
    filter_upwards [aeExcessZero] with x hx
    change f x - lower = 0 at hx
    rw [sub_eq_zero.mp hx]
    exact thresholdAboveLower
  simpa only [strictSuperlevel, not_le] using (ae_iff.mp aeAtMost)

/-- The null result uses the mean on the identical positive-area support. -/
theorem strictSuperlevelNullOfMeanEqLower {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} {lower threshold : ℝ}
    (areaPositive : 0 < μ.real Set.univ)
    (integrable : Integrable f μ)
    (boundedBelow : ∀ᵐ x ∂μ, lower ≤ f x)
    (thresholdAboveLower : lower ≤ threshold) (meanEqLower : supportMean μ f = lower) :
    μ (strictSuperlevel f threshold) = 0 :=
  strictSuperlevelNullOfIntegralEqLower integrable boundedBelow thresholdAboveLower
    ((div_eq_iff areaPositive.ne').mp meanEqLower)

end FiniteSupport

end GeoLean.Numerics.ThresholdSupportMeasure

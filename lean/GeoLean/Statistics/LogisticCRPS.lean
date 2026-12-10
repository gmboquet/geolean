import GeoLean.Statistics.LogisticLaw
import GeoLean.Statistics.ScalarCRPSSurvival
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Logistic CRPS from its two squared-CDF tails

For standardized coordinate `z`, the lower and upper primitives are
`softplus z - sigmoid z` and `-softplus (-z) - sigmoid z`.  Their boundary
values evaluate the threshold-integral definition of CRPS exactly.
-/

namespace GeoLean.Statistics.LogisticCRPS

open MeasureTheory Set Filter
open ContinuousRankedProbabilityScore (cdf score threshold)
open LogisticLaw
open scoped Topology

noncomputable section

/-- Primitive on `(-∞, y]` of the squared logistic CDF, including scale. -/
def lowerPrimitive (μ s x : ℝ) : ℝ :=
  s * (softplus (standardized μ s x) - cdfFunction μ s x)

/-- Primitive on `[y, ∞)` whose derivative is squared logistic survival. -/
def upperPrimitive (μ s x : ℝ) : ℝ :=
  -s * (softplus (-standardized μ s x) + cdfFunction μ s x)

private theorem standardized_tendsto_atTop' (μ s : ℝ) (hs : 0 < s) :
    Tendsto (standardized μ s) atTop atTop := by
  simpa only [standardized, sub_eq_add_neg] using
    (tendsto_atTop_add_const_right atTop (-μ) tendsto_id).atTop_div_const hs

private theorem standardized_tendsto_atBot' (μ s : ℝ) (hs : 0 < s) :
    Tendsto (standardized μ s) atBot atBot := by
  simpa only [standardized, sub_eq_add_neg] using
    (tendsto_atBot_add_const_right atBot (-μ) tendsto_id).atBot_div_const hs

theorem lowerPrimitive_hasDerivAt (μ s : ℝ) (hs : 0 < s) (x : ℝ) :
    HasDerivAt (lowerPrimitive μ s) (cdfFunction μ s x ^ 2) x := by
  have hz := standardized_hasDerivAt μ s hs x
  have hp := (softplus_hasDerivAt (standardized μ s x)).comp x hz
  have hc := cdfFunction_hasDerivAt μ s hs x
  convert (hp.sub hc).const_mul s using 1
  simp only [lowerPrimitive, cdfFunction, density]
  field_simp [hs.ne']
  ring

theorem upperPrimitive_hasDerivAt (μ s : ℝ) (hs : 0 < s) (x : ℝ) :
    HasDerivAt (upperPrimitive μ s) ((1 - cdfFunction μ s x) ^ 2) x := by
  have hz := standardized_hasDerivAt μ s hs x
  have hzn : HasDerivAt (fun x => -standardized μ s x) (-(1 / s)) x := by
    convert hz.neg using 1 <;> simp
  have hp := (softplus_hasDerivAt (-standardized μ s x)).comp x hzn
  have hc := cdfFunction_hasDerivAt μ s hs x
  convert (hp.add hc).const_mul (-s) using 1
  simp only [upperPrimitive, cdfFunction, density, Real.sigmoid_neg]
  field_simp [hs.ne']
  ring

theorem lowerPrimitive_tendsto_atBot (μ s : ℝ) (hs : 0 < s) :
    Tendsto (lowerPrimitive μ s) atBot (𝓝 0) := by
  have hz := standardized_tendsto_atBot' μ s hs
  have h := ((softplus_tendsto_atBot.comp hz).sub
    (cdfFunction_tendsto_atBot μ s hs)).const_mul s
  simpa [lowerPrimitive] using h

theorem upperPrimitive_tendsto_atTop (μ s : ℝ) (hs : 0 < s) :
    Tendsto (upperPrimitive μ s) atTop (𝓝 (-s)) := by
  have hz := standardized_tendsto_atTop' μ s hs
  have hp := softplus_tendsto_atBot.comp (tendsto_neg_atTop_atBot.comp hz)
  have h := (hp.add (cdfFunction_tendsto_atTop μ s hs)).const_mul (-s)
  change Tendsto (fun x => -s * (softplus (-standardized μ s x) + cdfFunction μ s x))
    atTop (𝓝 (-s))
  simpa only [Function.comp_apply, neg_mul, zero_add, mul_one] using h

set_option maxHeartbeats 800000 in
theorem cdf_sq_integrableOn_Iic (μ s : ℝ) (hs : 0 < s) (y : ℝ) :
    IntegrableOn (fun x => cdfFunction μ s x ^ 2) (Iic y) := by
  have hd (x : ℝ) : HasDerivAt (fun z => -lowerPrimitive μ s (-z))
      (cdfFunction μ s (-x) ^ 2) x := by
    have h := (lowerPrimitive_hasDerivAt μ s hs (-x)).comp x (hasDerivAt_neg' x)
    convert h.neg using 1 <;> simp
  have hl : Tendsto (fun z => -lowerPrimitive μ s (-z)) atTop (𝓝 0) := by
    have h := (lowerPrimitive_tendsto_atBot μ s hs).comp tendsto_neg_atTop_atBot
    simpa using h.neg
  have hi : IntegrableOn (fun z => cdfFunction μ s (-z) ^ 2) (Ioi (-y)) := by
    apply integrableOn_Ioi_deriv_of_nonneg' (fun x _ => hd x)
      (fun x _ => sq_nonneg (cdfFunction μ s (-x))) hl
  have hi' : IntegrableOn (fun z => cdfFunction μ s (-z) ^ 2) (Ici (-y)) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hi
  simpa only [neg_neg] using hi'.comp_neg_Iic

theorem survival_sq_integrableOn_Ioi (μ s : ℝ) (hs : 0 < s) (y : ℝ) :
    IntegrableOn (fun x => (1 - cdfFunction μ s x) ^ 2) (Ioi y) := by
  apply integrableOn_Ioi_deriv_of_nonneg'
    (fun x _ => upperPrimitive_hasDerivAt μ s hs x)
    (fun x _ => sq_nonneg (1 - cdfFunction μ s x))
  exact upperPrimitive_tendsto_atTop μ s hs

theorem lower_cdf_sq_integral (μ s : ℝ) (hs : 0 < s) (y : ℝ) :
    (∫ x in Iic y, cdfFunction μ s x ^ 2) =
      s * (softplus (standardized μ s y) - cdfFunction μ s y) := by
  rw [integral_Iic_of_hasDerivAt_of_tendsto'
    (fun x _ => lowerPrimitive_hasDerivAt μ s hs x)
    (cdf_sq_integrableOn_Iic μ s hs y) (lowerPrimitive_tendsto_atBot μ s hs), sub_zero]
  rfl

theorem upper_survival_sq_integral (μ s : ℝ) (hs : 0 < s) (y : ℝ) :
    (∫ x in Ioi y, (1 - cdfFunction μ s x) ^ 2) =
      s * (softplus (-standardized μ s y) + cdfFunction μ s y - 1) := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x _ => upperPrimitive_hasDerivAt μ s hs x)
    (survival_sq_integrableOn_Ioi μ s hs y) (upperPrimitive_tendsto_atTop μ s hs)]
  dsimp only [upperPrimitive]
  ring

/-- The exact threshold-loss decomposition for an arbitrary real observation. -/
theorem score_eq_softplus (μ s : ℝ) (hs : 0 < s) (y : ℝ) :
    score (law μ s) y =
      s * (softplus (standardized μ s y) + softplus (-standardized μ s y) - 1) := by
  letI := law_probability μ s hs
  have hloss : (fun x => (cdf (law μ s) x -
      (if x = y then 0 else threshold y x)) ^ 2) =
      (Iic y).indicator (fun x => cdfFunction μ s x ^ 2) +
        (Ioi y).indicator (fun x => (1 - cdfFunction μ s x) ^ 2) := by
    funext x
    by_cases hx : x ≤ y
    · have ht : (if x = y then 0 else threshold y x) = 0 := by
        by_cases hxy : x = y
        · simp [hxy]
        · have hlt : x < y := lt_of_le_of_ne hx hxy
          simp [hxy, threshold, hlt.not_ge]
      simp [hx, ht, cdf_eq μ s hs]
    · have hx' : y < x := lt_of_not_ge hx
      simp [Set.indicator, hx, hx', hx'.ne', hx'.le, threshold, cdf_eq μ s hs]
      ring
  rw [ScalarCRPSSurvival.score_eq_heaviside_at_observation (law μ s) y 0, hloss]
  change (∫ x, (Iic y).indicator (fun x => cdfFunction μ s x ^ 2) x +
    (Ioi y).indicator (fun x => (1 - cdfFunction μ s x) ^ 2) x) = _
  rw [integral_add ((integrable_indicator_iff measurableSet_Iic).mpr
      (cdf_sq_integrableOn_Iic μ s hs y)) ((integrable_indicator_iff measurableSet_Ioi).mpr
      (survival_sq_integrableOn_Ioi μ s hs y)),
    integral_indicator measurableSet_Iic, integral_indicator measurableSet_Ioi,
    lower_cdf_sq_integral μ s hs y, upper_survival_sq_integral μ s hs y]
  ring

/-- The score in the algebraic form printed in Taillardat et al. Appendix B(g). -/
theorem score_eq_logistic_formula (μ s : ℝ) (hs : 0 < s) (y : ℝ) :
    score (law μ s) y = s * (2 * Real.log (1 + Real.exp (standardized μ s y)) -
      1 - standardized μ s y) := by
  rw [score_eq_softplus μ s hs y, softplus_neg]
  simp only [softplus]
  ring

end

end GeoLean.Statistics.LogisticCRPS

import GeoLean.Statistics.TruncatedLogisticLaw
import GeoLean.Statistics.LogisticCRPS
import GeoLean.Statistics.ScalarCRPSSurvival
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# CRPS of a logistic law conditioned above zero

For `0 ≤ y`, the lower threshold area has a primitive obtained from the
ordinary logistic squared-CDF primitive by subtracting `2pF - p²`.
The upper area is the ordinary squared-survival area divided by `(1-p)²`.
Their sum gives a corrected closed form. The publisher's printed B(h)
formula is treated separately in `Taillardat2016TruncatedLogisticCRPS`.
-/

namespace GeoLean.Statistics.TruncatedLogisticCRPS

open MeasureTheory Set
open ContinuousRankedProbabilityScore (cdf score threshold)
open LogisticLaw (cdfFunction standardized softplus)
open TruncatedLogisticLaw (law p)

noncomputable section

/-- Primitive of `(F-p)²`, where `F` is the untruncated logistic CDF. -/
def shiftedLowerPrimitive (μ s x : ℝ) : ℝ :=
  s * ((1 - 2 * p μ s) * softplus (standardized μ s x) - cdfFunction μ s x) +
    (p μ s) ^ 2 * x

/-- Corrected B(h) score for a nonnegative observation. -/
def correctedReference (μ s y : ℝ) : ℝ :=
  y + (2 * p μ s - 1) * (μ + s * softplus (standardized μ s 0)) / (1 - p μ s) ^ 2 +
    s / (1 - p μ s) * (2 * softplus (-standardized μ s y) - 1)

theorem shiftedLowerPrimitive_hasDerivAt (μ s : ℝ) (hs : 0 < s) (x : ℝ) :
    HasDerivAt (shiftedLowerPrimitive μ s) ((cdfFunction μ s x - p μ s) ^ 2) x := by
  have hp := (LogisticLaw.softplus_hasDerivAt (standardized μ s x)).comp x
    (LogisticLaw.standardized_hasDerivAt μ s hs x)
  have hc := LogisticLaw.cdfFunction_hasDerivAt μ s hs x
  convert ((((hp.const_mul (1 - 2 * p μ s)).sub hc).const_mul s).add
    ((hasDerivAt_id x).const_mul ((p μ s) ^ 2))) using 1
  simp only [LogisticLaw.density, LogisticLaw.cdfFunction]
  field_simp [hs.ne']
  ring

private theorem continuous_shifted_cdf_sq (μ s : ℝ) :
    Continuous (fun x => (cdfFunction μ s x - p μ s) ^ 2) := by
  unfold cdfFunction standardized
  fun_prop

theorem shifted_cdf_sq_integrableOn_Ioc (μ s : ℝ) {a b : ℝ} :
    IntegrableOn (fun x => (cdfFunction μ s x - p μ s) ^ 2) (Ioc a b) := by
  exact (continuous_shifted_cdf_sq μ s).integrableOn_Ioc

theorem conditional_survival_sq_integrableOn_Ioi (μ s : ℝ) (hs : 0 < s) (y : ℝ) :
    IntegrableOn (fun x => ((1 - cdfFunction μ s x) / (1 - p μ s)) ^ 2) (Ioi y) := by
  simpa only [div_pow] using
    (LogisticCRPS.survival_sq_integrableOn_Ioi μ s hs y).div_const ((1 - p μ s) ^ 2)

theorem lower_shifted_cdf_sq_integral (μ s : ℝ) (hs : 0 < s) {y : ℝ} (hy : 0 ≤ y) :
    (∫ x in Ioc 0 y, (cdfFunction μ s x - p μ s) ^ 2) =
      shiftedLowerPrimitive μ s y - shiftedLowerPrimitive μ s 0 := by
  rw [← intervalIntegral.integral_of_le hy]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => shiftedLowerPrimitive_hasDerivAt μ s hs x)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mpr
      (shifted_cdf_sq_integrableOn_Ioc μ s (a := 0) (b := y)))

theorem lower_conditional_cdf_sq_integral (μ s : ℝ) (hs : 0 < s) {y : ℝ} (hy : 0 ≤ y) :
    (∫ x in Ioc 0 y, ((cdfFunction μ s x - p μ s) / (1 - p μ s)) ^ 2) =
      (shiftedLowerPrimitive μ s y - shiftedLowerPrimitive μ s 0) / (1 - p μ s) ^ 2 := by
  simp_rw [div_pow]
  rw [integral_div, lower_shifted_cdf_sq_integral μ s hs hy]

theorem upper_conditional_survival_sq_integral (μ s : ℝ) (hs : 0 < s) (y : ℝ) :
    (∫ x in Ioi y, ((1 - cdfFunction μ s x) / (1 - p μ s)) ^ 2) =
      s * (softplus (-standardized μ s y) + cdfFunction μ s y - 1) / (1 - p μ s) ^ 2 := by
  simp_rw [div_pow]
  rw [integral_div, LogisticCRPS.upper_survival_sq_integral μ s hs y]

/-- The conditional score is the sum of its two explicit threshold areas. -/
theorem score_eq_threshold_integrals (μ s : ℝ) (hs : 0 < s) {y : ℝ} (hy : 0 ≤ y) :
    score (law μ s) y =
      (∫ x in Ioc 0 y, ((cdfFunction μ s x - p μ s) / (1 - p μ s)) ^ 2) +
        ∫ x in Ioi y, ((1 - cdfFunction μ s x) / (1 - p μ s)) ^ 2 := by
  letI := TruncatedLogisticLaw.law_probability μ s hs
  have hloss : (fun x => (cdf (law μ s) x -
      (if x = y then 0 else threshold y x)) ^ 2) =
      (Ioc 0 y).indicator (fun x => ((cdfFunction μ s x - p μ s) / (1 - p μ s)) ^ 2) +
        (Ioi y).indicator (fun x => ((1 - cdfFunction μ s x) / (1 - p μ s)) ^ 2) := by
    funext x
    by_cases hx0 : x ≤ 0
    · have hxy : x ≤ y := hx0.trans hy
      have ht : (if x = y then 0 else threshold y x) = 0 := by
        by_cases hxy' : x = y
        · simp [hxy']
        · have hlt : x < y := lt_of_le_of_ne hxy hxy'
          simp [hxy', threshold, hlt.not_ge]
      have hx0' : ¬0 < x := not_lt_of_ge hx0
      have hxy' : ¬y < x := not_lt_of_ge hxy
      simp [Set.indicator, hx0', hxy', ht, TruncatedLogisticLaw.cdf_of_nonpos μ s hx0]
    · have hx0' : 0 < x := lt_of_not_ge hx0
      by_cases hxy : x ≤ y
      · have ht : (if x = y then 0 else threshold y x) = 0 := by
          by_cases hxy' : x = y
          · simp [hxy']
          · have hlt : x < y := lt_of_le_of_ne hxy hxy'
            simp [hxy', threshold, hlt.not_ge]
        rw [TruncatedLogisticLaw.cdf_of_nonneg μ s hs hx0'.le]
        simp [Set.indicator, hx0', hxy, ht]
      · have hxy' : y < x := lt_of_not_ge hxy
        have ht : (if x = y then 0 else threshold y x) = 1 := by
          simp [hxy'.ne', threshold, hxy'.le]
        rw [TruncatedLogisticLaw.cdf_of_nonneg μ s hs hx0'.le]
        simp [Set.indicator, hx0', hxy, hxy', ht]
        field_simp [(TruncatedLogisticLaw.one_sub_p_pos μ s).ne']
        ring
  rw [ScalarCRPSSurvival.score_eq_heaviside_at_observation (law μ s) y 0, hloss]
  change (∫ x, (Ioc 0 y).indicator
    (fun x => ((cdfFunction μ s x - p μ s) / (1 - p μ s)) ^ 2) x +
      (Ioi y).indicator (fun x => ((1 - cdfFunction μ s x) / (1 - p μ s)) ^ 2) x) = _
  rw [integral_add ((integrable_indicator_iff measurableSet_Ioc).mpr (by
      simpa only [div_pow] using
        (shifted_cdf_sq_integrableOn_Ioc μ s (a := 0) (b := y)).div_const ((1 - p μ s) ^ 2)))
    ((integrable_indicator_iff measurableSet_Ioi).mpr
      (conditional_survival_sq_integrableOn_Ioi μ s hs y)),
    integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioi]

/-- The two primitive evaluations give the corrected closed form. -/
theorem score_eq_correctedReference (μ s : ℝ) (hs : 0 < s) {y : ℝ} (hy : 0 ≤ y) :
    score (law μ s) y = correctedReference μ s y := by
  rw [score_eq_threshold_integrals μ s hs hy,
    lower_conditional_cdf_sq_integral μ s hs hy,
    upper_conditional_survival_sq_integral μ s hs y]
  have hq : 1 - p μ s ≠ 0 := (TruncatedLogisticLaw.one_sub_p_pos μ s).ne'
  simp only [correctedReference, shiftedLowerPrimitive, LogisticLaw.softplus_neg]
  rw [show cdfFunction μ s 0 = p μ s from rfl]
  simp only [standardized]
  field_simp [hq, hs.ne']
  ring

/-- Conditional survival above zero is the ordinary survival divided by `1-p`. -/
theorem survival_of_pos (μ s : ℝ) (hs : 0 < s) {x : ℝ} (hx : 0 < x) :
    ScalarCRPSSurvival.survival (law μ s) x = (1 - cdfFunction μ s x) / (1 - p μ s) := by
  have hq : 1 - p μ s ≠ 0 := (TruncatedLogisticLaw.one_sub_p_pos μ s).ne'
  rw [ScalarCRPSSurvival.survival, TruncatedLogisticLaw.cdf_of_nonneg μ s hs hx.le]
  field_simp [hq]
  ring

/-- Below the support, the score is the value at zero minus the observation. -/
theorem score_of_nonpos (μ s : ℝ) (hs : 0 < s) {y : ℝ} (hy : y ≤ 0) :
    score (law μ s) y = -y + correctedReference μ s 0 := by
  letI := TruncatedLogisticLaw.law_probability μ s hs
  have hS : IntegrableOn (fun x => ScalarCRPSSurvival.survival (law μ s) x ^ 2) (Ioi 0) := by
    apply (conditional_survival_sq_integrableOn_Ioi μ s hs 0).congr_fun _ measurableSet_Ioi
    intro x hx
    change ((1 - cdfFunction μ s x) / (1 - p μ s)) ^ 2 =
      ScalarCRPSSurvival.survival (law μ s) x ^ 2
    exact congrArg (· ^ 2) (survival_of_pos μ s hs hx).symm
  have hy' := ScalarCRPSSurvival.score_of_le_threshold (law μ s)
    (fun x hx => TruncatedLogisticLaw.cdf_of_neg μ s hx) hy hS
  have h0 := ScalarCRPSSurvival.score_of_le_threshold (law μ s)
    (fun x hx => TruncatedLogisticLaw.cdf_of_neg μ s hx) (le_refl 0) hS
  rw [score_eq_correctedReference μ s hs (le_refl 0)] at h0
  linarith

/-- CRPS is nonnegative for every real observation and every choice of parameters. -/
theorem score_nonneg (μ s y : ℝ) : 0 ≤ score (law μ s) y := by
  exact integral_nonneg (fun x => sq_nonneg _)

end

end GeoLean.Statistics.TruncatedLogisticCRPS

import GeoLean.Statistics.LogLogisticCRPS
import GeoLean.Statistics.BetaLaw

/-!
# Unconditional analytic bridges for the log-logistic law

For `a > 0` and `b > 1`, the quantile change of variables
`u ↦ a * (u / (1 - u)) ^ (1 / b)` identifies the log-logistic law with the
pushforward of the uniform law on `(0, 1)`.  The first two moment premises in
`LogLogisticCRPS.AnalyticBridges` then follow from normalization and the first
moment of a beta law.  No field of `AnalyticBridges` is assumed here.

The remaining truncated-moment calculation is reduced to the CDF of the beta
law with parameters `1 + 1 / b` and `1 - 1 / b`.  Its identification with the
printed hypergeometric expression is kept separate from the proved complete
moment bridges.
-/

namespace GeoLean.Statistics.LogLogisticAnalyticBridges

open MeasureTheory Set
open ProbabilityTheory (beta)
open ContinuousRankedProbabilityScore (cdf)
open LogLogisticLaw (law)
open LogLogisticCRPS (meanReference weightedMeanReference lowerMomentReference)

noncomputable section

/-- The log-logistic quantile, with the standard `Real.rpow` convention outside
the open unit interval.  Only its restriction to `(0, 1)` is used. -/
def quantile (a b u : ℝ) : ℝ := a * (u / (1 - u)) ^ (1 / b)

theorem quantile_measurable (a b : ℝ) : Measurable (quantile a b) := by
  unfold quantile
  fun_prop

theorem quantile_pos {a b u : ℝ} (ha : 0 < a) (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 < quantile a b u :=
  mul_pos ha (Real.rpow_pos_of_pos (div_pos hu.1 (sub_pos.mpr hu.2)) _)

/-- On the unit interval, the quantile inequality is the rational-power CDF
inequality. -/
theorem quantile_le_iff {a b u y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : u ∈ Ioo (0 : ℝ) 1) (hy : 0 < y) :
    quantile a b u ≤ y ↔ u ≤ y ^ b / (a ^ b + y ^ b) := by
  have hr : 0 ≤ u / (1 - u) := (div_pos hu.1 (sub_pos.mpr hu.2)).le
  have hya : 0 ≤ y / a := (div_pos hy ha).le
  have hden : 0 < a ^ b + y ^ b :=
    add_pos (Real.rpow_pos_of_pos ha b) (Real.rpow_pos_of_pos hy b)
  rw [quantile]
  calc
    a * (u / (1 - u)) ^ (1 / b) ≤ y ↔
        a * (u / (1 - u)) ^ (1 / b) ≤ a * (y / a) := by
      rw [show a * (y / a) = y by field_simp]
    _ ↔ (u / (1 - u)) ^ (1 / b) ≤ y / a := mul_le_mul_iff_right₀ ha
    _ ↔ u / (1 - u) ≤ (y / a) ^ b := by
      simpa only [one_div] using Real.rpow_inv_le_iff_of_pos hr hya hb
    _ ↔ u ≤ y ^ b / (a ^ b + y ^ b) := by
      rw [Real.div_rpow hy.le ha.le,
        div_le_div_iff₀ (sub_pos.mpr hu.2) (Real.rpow_pos_of_pos ha b),
        le_div_iff₀ hden]
      ring_nf
      constructor <;> intro h <;> linarith

/-- Strict form of `quantile_le_iff`. -/
theorem quantile_lt_iff {a b u y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : u ∈ Ioo (0 : ℝ) 1) (hy : 0 < y) :
    quantile a b u < y ↔ u < y ^ b / (a ^ b + y ^ b) := by
  have hr : 0 ≤ u / (1 - u) := (div_pos hu.1 (sub_pos.mpr hu.2)).le
  have hya : 0 ≤ y / a := (div_pos hy ha).le
  have hden : 0 < a ^ b + y ^ b :=
    add_pos (Real.rpow_pos_of_pos ha b) (Real.rpow_pos_of_pos hy b)
  rw [quantile]
  calc
    a * (u / (1 - u)) ^ (1 / b) < y ↔
        a * (u / (1 - u)) ^ (1 / b) < a * (y / a) := by
      rw [show a * (y / a) = y by field_simp]
    _ ↔ (u / (1 - u)) ^ (1 / b) < y / a := mul_lt_mul_iff_right₀ ha
    _ ↔ u / (1 - u) < (y / a) ^ b := by
      simpa only [one_div] using Real.rpow_inv_lt_iff_of_pos hr hya hb
    _ ↔ u < y ^ b / (a ^ b + y ^ b) := by
      rw [Real.div_rpow hy.le ha.le,
        div_lt_div_iff₀ (sub_pos.mpr hu.2) (Real.rpow_pos_of_pos ha b),
        lt_div_iff₀ hden]
      ring_nf
      constructor <;> intro h <;> linarith

/-- The uniform beta density on the real line. -/
theorem uniform_density (u : ℝ) :
    BetaLaw.density 1 1 u = if u ∈ Ioo (0 : ℝ) 1 then 1 else 0 := by
  have hbeta : beta 1 1 = 1 := by
    simp [ProbabilityTheory.beta, show (1 : ℝ) + 1 = 2 by norm_num]
  simp [BetaLaw.density, ProbabilityTheory.betaPDFReal, hbeta]

/-- The CDF of `Beta(1, 1)` on the closed unit interval. -/
theorem uniform_cdf {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    cdf (BetaLaw.law 1 1) u = u := by
  have h := BetaLaw.setIntegral_density 1 1 zero_lt_one zero_lt_one
    (fun _ => 1) (measurableSet_Iic (a := u))
  rw [setIntegral_const, smul_eq_mul, mul_one] at h
  simp only [mul_one] at h
  change (BetaLaw.law 1 1).real (Iic u) = u
  rw [h]
  calc
    (∫ x in Iic u, BetaLaw.density 1 1 x) = ∫ x in Ioc 0 u, (1 : ℝ) := by
      rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ioc]
      apply integral_congr_ae
      have hne : ∀ᵐ x : ℝ, x ≠ (1 : ℝ) := by simp [ae_iff, measure_singleton]
      filter_upwards [hne] with x hx1ne
      by_cases hx0 : 0 < x
      · by_cases hxu : x ≤ u
        · by_cases hx1 : x < 1
          · simp [uniform_density, hx0, hx1, hxu]
          · exact (hx1ne (le_antisymm (hxu.trans hu1) (le_of_not_gt hx1))).elim
        · simp [hxu]
      · simp [uniform_density, hx0]
    _ = u := by simp [hu0]

/-- CDF of the quantile pushforward of the uniform beta law. -/
theorem cdf_map_quantile (a b y : ℝ) (ha : 0 < a) (hb : 0 < b) :
    cdf ((BetaLaw.law 1 1).map (quantile a b)) y =
      LogLogisticLaw.cdfFunction a b y := by
  letI := BetaLaw.probability 1 1 zero_lt_one zero_lt_one
  letI : IsProbabilityMeasure ((BetaLaw.law 1 1).map (quantile a b)) :=
    Measure.isProbabilityMeasure_map (quantile_measurable a b).aemeasurable
  change ((BetaLaw.law 1 1).map (quantile a b)).real (Iic y) = _
  rw [map_measureReal_apply (quantile_measurable a b) measurableSet_Iic]
  by_cases hy : 0 < y
  · have hden : 0 < a ^ b + y ^ b :=
      add_pos (Real.rpow_pos_of_pos ha b) (Real.rpow_pos_of_pos hy b)
    have hz0 : 0 ≤ y ^ b / (a ^ b + y ^ b) :=
      (div_pos (Real.rpow_pos_of_pos hy b) hden).le
    have hz1 : y ^ b / (a ^ b + y ^ b) ≤ 1 := by
      rw [div_le_one hden]
      exact le_add_of_nonneg_left (Real.rpow_nonneg ha.le b)
    have hpre : quantile a b ⁻¹' Iic y =ᵐ[BetaLaw.law 1 1]
        Iic (y ^ b / (a ^ b + y ^ b)) := by
      filter_upwards [BetaLaw.ae_support 1 1] with u hu
      exact propext (quantile_le_iff ha hb hu hy)
    rw [measureReal_congr hpre]
    change cdf (BetaLaw.law 1 1) (y ^ b / (a ^ b + y ^ b)) = _
    rw [uniform_cdf hz0 hz1]
    simp [LogLogisticLaw.cdfFunction, hy]
  · have hpre : quantile a b ⁻¹' Iic y =ᵐ[BetaLaw.law 1 1] (∅ : Set ℝ) := by
      filter_upwards [BetaLaw.ae_support 1 1] with u hu
      apply propext
      change quantile a b u ≤ y ↔ False
      exact iff_false_intro (not_le_of_gt ((le_of_not_gt hy).trans_lt (quantile_pos ha hu)))
    rw [measureReal_congr hpre, measureReal_empty]
    simp [LogLogisticLaw.cdfFunction, hy]

/-- The log-logistic law is the quantile pushforward of the uniform law. -/
theorem law_eq_map_quantile (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    law a b = (BetaLaw.law 1 1).map (quantile a b) := by
  letI := BetaLaw.probability 1 1 zero_lt_one zero_lt_one
  letI : IsProbabilityMeasure ((BetaLaw.law 1 1).map (quantile a b)) :=
    Measure.isProbabilityMeasure_map (quantile_measurable a b).aemeasurable
  apply Measure.eq_of_cdf
  ext y
  rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real]
  exact (LogLogisticLaw.cdf_eq a b ha hb y).trans
    (cdf_map_quantile a b y ha hb).symm

@[simp] theorem cdf_at_quantile {a b u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : u ∈ Ioo (0 : ℝ) 1) : cdf (law a b) (quantile a b u) = u := by
  rw [law_eq_map_quantile a b ha hb, cdf_map_quantile a b _ ha hb]
  have hq := quantile_pos (b := b) ha hu
  simp only [LogLogisticLaw.cdfFunction, if_pos hq]
  apply le_antisymm
  · by_contra h
    have hlt : u < (quantile a b u) ^ b / (a ^ b + (quantile a b u) ^ b) :=
      lt_of_not_ge h
    exact (lt_irrefl (quantile a b u)) ((quantile_lt_iff ha hb hu hq).mpr hlt)
  · exact (quantile_le_iff ha hb hu hq).mp le_rfl

/-- The quantile is the normalized beta density with the shifted shape
parameters on its support; outside that support both densities vanish. -/
theorem uniform_density_mul_quantile (a b u : ℝ) (hb : 1 < b) :
    BetaLaw.density 1 1 u * quantile a b u =
      a * beta (1 + 1 / b) (1 - 1 / b) *
        BetaLaw.density (1 + 1 / b) (1 - 1 / b) u := by
  by_cases hu : u ∈ Ioo (0 : ℝ) 1
  · have hbeta : beta (1 + 1 / b) (1 - 1 / b) ≠ 0 :=
      (ProbabilityTheory.beta_pos (by positivity) (by
        have : 1 / b < 1 := (div_lt_one (zero_lt_one.trans hb)).mpr hb
        linarith)).ne'
    rw [uniform_density, if_pos hu, one_mul]
    unfold quantile BetaLaw.density ProbabilityTheory.betaPDFReal
    rw [if_pos (show 0 < u ∧ u < 1 from hu)]
    rw [show 1 + 1 / b - 1 = 1 / b by ring,
      show 1 - 1 / b - 1 = -(1 / b) by ring,
      Real.div_rpow hu.1.le (sub_nonneg.mpr hu.2.le),
      Real.rpow_neg (sub_nonneg.mpr hu.2.le)]
    rw [div_eq_mul_inv]
    simp only [one_div]
    have hbeta' : beta (1 + b⁻¹) (1 - b⁻¹) ≠ 0 := by
      simpa only [one_div] using hbeta
    calc
      a * (u ^ b⁻¹ * ((1 - u) ^ b⁻¹)⁻¹) =
          a * (u ^ b⁻¹ * ((1 - u) ^ b⁻¹)⁻¹) * 1 := by ring
      _ = a * (u ^ b⁻¹ * ((1 - u) ^ b⁻¹)⁻¹) *
          (beta (1 + b⁻¹) (1 - b⁻¹) * (beta (1 + b⁻¹) (1 - b⁻¹))⁻¹) := by
        rw [mul_inv_cancel₀ hbeta']
      _ = _ := by ring
  · rw [uniform_density, if_neg hu, zero_mul]
    unfold BetaLaw.density ProbabilityTheory.betaPDFReal
    rw [if_neg (show ¬ (0 < u ∧ u < 1) from hu)]
    ring

/-- First complete moment, with no analytic premise assumed. -/
theorem first_moment (a b : ℝ) (ha : 0 < a) (hb : 1 < b) :
    (∫ x, x ∂law a b) = meanReference a b := by
  have hp : 0 < 1 + 1 / b := by positivity
  have hq : 0 < 1 - 1 / b := by
    have h : 1 / b < 1 := (div_lt_one (zero_lt_one.trans hb)).mpr hb
    linarith
  letI := BetaLaw.probability (1 + 1 / b) (1 - 1 / b) hp hq
  rw [law_eq_map_quantile a b ha (zero_lt_one.trans hb),
    integral_map (f := fun x : ℝ => x) (quantile_measurable a b).aemeasurable
      continuous_id.aestronglyMeasurable,
    BetaLaw.integral_density 1 1 zero_lt_one zero_lt_one]
  simp_rw [uniform_density_mul_quantile a b _ hb, integral_const_mul]
  have hnorm := BetaLaw.integral_density (1 + 1 / b) (1 - 1 / b) hp hq (fun _ => 1)
  simp only [mul_one] at hnorm
  rw [← hnorm, integral_const, measureReal_univ_eq_one, one_smul, mul_one,
    LogLogisticCRPS.meanReference_eq_beta a b hb]

/-- Weighted version of `uniform_density_mul_quantile`. -/
theorem uniform_density_mul_quantile_mul (a b u : ℝ) (hb : 1 < b) :
    BetaLaw.density 1 1 u * (quantile a b u * u) =
      a * beta (1 + 1 / b) (1 - 1 / b) *
        (BetaLaw.density (1 + 1 / b) (1 - 1 / b) u * u) := by
  calc
    BetaLaw.density 1 1 u * (quantile a b u * u) =
        (BetaLaw.density 1 1 u * quantile a b u) * u := by ring
    _ = (a * beta (1 + 1 / b) (1 - 1 / b) *
        BetaLaw.density (1 + 1 / b) (1 - 1 / b) u) * u := by
      rw [uniform_density_mul_quantile a b u hb]
    _ = _ := by ring

private theorem measurable_cdf (F : Measure ℝ) [IsProbabilityMeasure F] :
    Measurable (cdf F) := by
  have h : cdf F = (ProbabilityTheory.cdf F : ℝ → ℝ) :=
    funext fun x => (ProbabilityTheory.cdf_eq_real F x).symm
  rw [h]
  exact (ProbabilityTheory.monotone_cdf F).measurable

/-- CDF-weighted first complete moment, also without an analytic premise. -/
theorem cdf_weighted_first_moment (a b : ℝ) (ha : 0 < a) (hb : 1 < b) :
    (∫ x, x * cdf (law a b) x ∂law a b) = weightedMeanReference a b := by
  have hp : 0 < 1 + 1 / b := by positivity
  have hq : 0 < 1 - 1 / b := by
    have h : 1 / b < 1 := (div_lt_one (zero_lt_one.trans hb)).mpr hb
    linarith
  letI := BetaLaw.probability 1 1 zero_lt_one zero_lt_one
  rw [law_eq_map_quantile a b ha (zero_lt_one.trans hb)]
  letI : IsProbabilityMeasure ((BetaLaw.law 1 1).map (quantile a b)) :=
    Measure.isProbabilityMeasure_map (quantile_measurable a b).aemeasurable
  rw [integral_map (f := fun x : ℝ =>
      x * cdf ((BetaLaw.law 1 1).map (quantile a b)) x)
    (quantile_measurable a b).aemeasurable
    (measurable_id.mul (measurable_cdf _)).aestronglyMeasurable]
  have hfun : (fun u => quantile a b u *
      cdf ((BetaLaw.law 1 1).map (quantile a b)) (quantile a b u)) =ᵐ[
      BetaLaw.law 1 1] (fun u => quantile a b u * u) := by
    filter_upwards [BetaLaw.ae_support 1 1] with u hu
    rw [← law_eq_map_quantile a b ha (zero_lt_one.trans hb), cdf_at_quantile ha
      (zero_lt_one.trans hb) hu]
  rw [integral_congr_ae hfun, BetaLaw.integral_density 1 1 zero_lt_one zero_lt_one]
  simp_rw [uniform_density_mul_quantile_mul a b _ hb, integral_const_mul]
  have hmean := BetaLaw.first_moment (1 + 1 / b) (1 - 1 / b) hp hq
  rw [BetaLaw.integral_density (1 + 1 / b) (1 - 1 / b) hp hq (fun u => u)] at hmean
  rw [hmean, LogLogisticCRPS.weightedMeanReference,
    LogLogisticCRPS.meanReference_eq_beta a b hb]
  have hb0 : b ≠ 0 := (zero_lt_one.trans hb).ne'
  field_simp [hb0]
  ring

/-- The positive truncated moment is a normalized incomplete beta integral.
This is an unconditional reduction of the third premise, not an additional
hypothesis. -/
theorem lower_first_moment_eq_beta_cdf (a b y : ℝ) (ha : 0 < a) (hb : 1 < b)
    (hy : 0 < y) :
    (∫ x in Iic y, x ∂law a b) =
      a * beta (1 + 1 / b) (1 - 1 / b) *
        cdf (BetaLaw.law (1 + 1 / b) (1 - 1 / b))
          (y ^ b / (a ^ b + y ^ b)) := by
  have hp : 0 < 1 + 1 / b := by positivity
  have hq : 0 < 1 - 1 / b := by
    have h : 1 / b < 1 := (div_lt_one (zero_lt_one.trans hb)).mpr hb
    linarith
  letI := BetaLaw.probability 1 1 zero_lt_one zero_lt_one
  rw [← integral_indicator measurableSet_Iic,
    law_eq_map_quantile a b ha (zero_lt_one.trans hb),
    integral_map (f := (Iic y).indicator (fun x : ℝ => x))
      (quantile_measurable a b).aemeasurable
      (measurable_id.indicator measurableSet_Iic).aestronglyMeasurable]
  have hfun : (fun u => (Iic y).indicator (fun x : ℝ => x) (quantile a b u)) =ᵐ[
      BetaLaw.law 1 1]
      ((Iic (y ^ b / (a ^ b + y ^ b))).indicator (quantile a b)) := by
    filter_upwards [BetaLaw.ae_support 1 1] with u hu
    by_cases huy : u ≤ y ^ b / (a ^ b + y ^ b)
    · have hqy : quantile a b u ≤ y := (quantile_le_iff ha
        (zero_lt_one.trans hb) hu hy).mpr huy
      simp [Set.indicator, huy, hqy]
    · have hqy : ¬ quantile a b u ≤ y := fun h => huy ((quantile_le_iff ha
        (zero_lt_one.trans hb) hu hy).mp h)
      simp [Set.indicator, huy, hqy]
  rw [integral_congr_ae hfun, integral_indicator measurableSet_Iic,
    BetaLaw.setIntegral_density 1 1 zero_lt_one zero_lt_one _ measurableSet_Iic]
  simp_rw [uniform_density_mul_quantile a b _ hb, integral_const_mul]
  congr 1
  have hcdf := BetaLaw.setIntegral_density (1 + 1 / b) (1 - 1 / b) hp hq
    (fun _ => 1) (measurableSet_Iic (a := y ^ b / (a ^ b + y ^ b)))
  rw [setIntegral_const, smul_eq_mul, mul_one] at hcdf
  simp only [mul_one] at hcdf
  exact hcdf.symm

/-
Failed derivation retained for the final hypergeometric identification.

Writing `z = y^b / (a^b + y^b)`, the preceding theorem and Euler's integral
representation reduce the third premise to

  `a * B(p, q) * cdf (BetaLaw.law p q) z =
    y * (1 - z) * (₂F₁ 1 1 p z - 1)`,  `p = 1 + 1/b`, `q = 1 - 1/b`.

Expanding `ProbabilityTheory.betaPDFReal` and using
`ordinaryHypergeometric_eq_tsum` gives the equivalent termwise calculation

  `a * ∫ u in Ioc 0 z, u^(p-1) * (1-u)^(q-1) =
    a * z^(1/b) * (1-z)^(-1/b) * ∑' n : ℕ, ...`.

The available ordinary-hypergeometric module supplies the power series and its
radius, but no Euler-integral or incomplete-beta evaluation theorem.  Closing
this last step requires a proved Euler-integral identity (including justified
series/integral interchange), so no truncated-moment equality is asserted.
-/

end

end GeoLean.Statistics.LogLogisticAnalyticBridges

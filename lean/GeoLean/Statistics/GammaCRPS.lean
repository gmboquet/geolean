import GeoLean.Statistics.GammaLaw
import GeoLean.Statistics.ScalarCDFWeightedIntegral
import Mathlib.Probability.Distributions.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Gamma score from truncated first moments

The derivative of the boundary term x times the gamma density gives
the correction to an upper first moment. Its integral under the
original law is a normalizer ratio with doubled shape and rate.
-/

namespace GeoLean.Statistics.GammaCRPS

open MeasureTheory Set
open GammaLaw (law density)
open ProbabilityTheory (gammaPDFReal beta)
open ContinuousRankedProbabilityScore (cdf score)

noncomputable section

private def rawBoundary (a r x : ℝ) : ℝ := (r ^ a / Real.Gamma a) * x ^ a * Real.exp (-(r * x))

private def kernelDerivative (a r x : ℝ) : ℝ := density a r x * (a - r * x)

private theorem density_mul_eq_rawBoundary (a r : ℝ) {x : ℝ} (hx : 0 < x) :
    density a r x * x = rawBoundary a r x := by
  simp only [density, gammaPDFReal, if_pos hx.le, rawBoundary, Real.rpow_sub_one hx.ne']
  field_simp [hx.ne']

private theorem rawBoundary_hasDerivAt (a r : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (rawBoundary a r) (kernelDerivative a r x) x := by
  have hp := Real.hasDerivAt_rpow_const (p := a) (Or.inl hx.ne')
  have he : HasDerivAt (fun t => Real.exp (-(r * t))) (-r * Real.exp (-(r * x))) x := by
    simpa only [id_eq, mul_one, mul_comm (Real.exp _)] using
      (((hasDerivAt_id x).const_mul r).neg).exp
  convert (hp.const_mul (r ^ a / Real.Gamma a)).mul he using 1
  simp only [kernelDerivative, density, gammaPDFReal, if_pos hx.le, Real.rpow_sub_one hx.ne']
  field_simp [hx.ne']
  ring

private theorem kernelDerivative_integrable (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    Integrable (kernelDerivative a r) := by
  letI := GammaLaw.probability a r ha hr
  apply (GammaLaw.integrable_iff_density a r ha hr (fun x => a - r * x)).mp
  exact (integrable_const a).sub ((GammaLaw.integrable_id a r ha hr).const_mul r)

private theorem kernelDerivative_zero (a r : ℝ) {x : ℝ} (hx : x < 0) :
    kernelDerivative a r x = 0 := by
  simp [kernelDerivative, density, gammaPDFReal, not_le.mpr hx]

private theorem derivative_lower_integral (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (y : ℝ) :
    (∫ x in Iic y, kernelDerivative a r x) = density a r y * y := by
  rcases lt_trichotomy y 0 with hy | hy | hy
  · rw [setIntegral_eq_zero_of_forall_eq_zero
      (fun x hx => kernelDerivative_zero a r (hx.trans_lt hy))]
    simp [density, gammaPDFReal, not_le.mpr hy]
  · subst y
    rw [← setIntegral_congr_set (Iio_ae_eq_Iic (μ := volume))]
    simp only [mul_zero]
    exact setIntegral_eq_zero_of_forall_eq_zero (fun _ hx => kernelDerivative_zero a r hx)
  · have hcont : ContinuousOn (rawBoundary a r) (Icc 0 y) := by
      unfold rawBoundary
      have hp : Continuous (fun x : ℝ => x ^ a) := continuous_id.rpow_const (fun _ => Or.inr ha.le)
      exact ((continuous_const.mul hp).mul (by fun_prop)).continuousOn
    have hder : ∀ x ∈ Ioo 0 y, HasDerivAt (rawBoundary a r) (kernelDerivative a r x) x :=
      fun _ hx => rawBoundary_hasDerivAt a r hx.1
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.le hcont hder
      (kernelDerivative_integrable a r ha hr).intervalIntegrable
    rw [intervalIntegral.integral_of_le hy.le] at h
    have hun : Iio (0 : ℝ) ∪ Icc 0 y = Iic y := Iio_union_Icc_eq_Iic hy.le
    have hz : (∫ x in Iio (0 : ℝ), kernelDerivative a r x) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero (fun _ hx => kernelDerivative_zero a r hx)
    have hd : Disjoint (Iio (0 : ℝ)) (Icc 0 y) :=
      disjoint_left.mpr fun _ hx hq => (not_lt_of_ge hq.1) hx
    rw [← hun, setIntegral_union hd measurableSet_Icc
      (kernelDerivative_integrable a r ha hr).integrableOn
      (kernelDerivative_integrable a r ha hr).integrableOn, hz, zero_add,
      ← setIntegral_congr_set (Ioc_ae_eq_Icc (μ := volume)), h,
      density_mul_eq_rawBoundary a r hy]
    simp [rawBoundary, Real.zero_rpow ha.ne']

theorem lower_first_moment_eq_density (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (y : ℝ) :
    (∫ x in Iic y, x ∂law a r) = a / r * cdf (law a r) y -
      y * density a r y / r := by
  letI := GammaLaw.probability a r ha hr
  have h : (∫ x in Iic y, (a - r * x) ∂law a r) = density a r y * y := by
    rw [GammaLaw.setIntegral_density a r ha hr _ measurableSet_Iic]
    exact derivative_lower_integral a r ha hr y
  have hi : Integrable (fun x : ℝ => x) (law a r) := GammaLaw.integrable_id a r ha hr
  rw [integral_sub (integrable_const a).integrableOn (hi.const_mul r).integrableOn,
    setIntegral_const, smul_eq_mul, integral_const_mul] at h
  change cdf (law a r) y * a - r * (∫ x in Iic y, x ∂law a r) = _ at h
  field_simp [hr.ne'] at h ⊢
  linarith only [h]

/-- Compatibility with the shifted-shape representation; the printed formula
below is proved directly from `lower_first_moment_eq_density` instead. -/
theorem cdf_shift (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (y : ℝ) :
    a / r * cdf (law (a + 1) r) y =
      a / r * cdf (law a r) y - y * density a r y / r := by
  have h := lower_first_moment_eq_density a r ha hr y
  rw [GammaLaw.lower_first_moment a r ha hr y] at h
  exact h

theorem upper_first_moment (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (y : ℝ) :
    (∫ x in Ioi y, x ∂law a r) = a / r * (1 - cdf (law a r) y) +
      density a r y * y / r := by
  letI := GammaLaw.probability a r ha hr
  have hi : Integrable (fun x : ℝ => x) (law a r) := GammaLaw.integrable_id a r ha hr
  have hk : Integrable (kernelDerivative a r) := kernelDerivative_integrable a r ha hr
  have htotal : (∫ x, kernelDerivative a r x) = 0 := by
    change (∫ x, density a r x * (a - r * x)) = 0
    rw [← GammaLaw.integral_density a r ha hr (fun x => a - r * x),
      integral_sub (integrable_const a) (hi.const_mul r), integral_const,
      measureReal_univ_eq_one, one_smul, integral_const_mul,
      GammaLaw.first_moment a r ha hr]
    field_simp [hr.ne']
    ring
  have hupper : (∫ x in Ioi y, kernelDerivative a r x) = -density a r y * y := by
    rw [← compl_Iic, setIntegral_compl measurableSet_Iic hk, htotal,
      derivative_lower_integral a r ha hr]
    ring
  have h : (∫ x in Ioi y, (a - r * x) ∂law a r) = -density a r y * y := by
    rw [GammaLaw.setIntegral_density a r ha hr _ measurableSet_Ioi]
    exact hupper
  rw [integral_sub (integrable_const a).integrableOn (hi.const_mul r).integrableOn,
    setIntegral_const, smul_eq_mul, integral_const_mul] at h
  have htail : (law a r).real (Ioi y) = 1 - cdf (law a r) y := by
    rw [cdf, ← compl_Iic, measureReal_compl measurableSet_Iic, measureReal_univ_eq_one]
  rw [htail] at h
  change (1 - cdf (law a r) y) * a - r * (∫ x in Ioi y, x ∂law a r) = _ at h
  field_simp [hr.ne'] at h ⊢
  linarith only [h]

/-- Density-overlap coefficient for the doubled-shape, doubled-rate gamma law. -/
def overlap (a : ℝ) : ℝ := Real.Gamma (2 * a) / ((2 : ℝ) ^ (2 * a) * Real.Gamma a ^ 2)

private theorem density_overlap (a r : ℝ) (ha : 0 < a) (hr : 0 < r) {x : ℝ} (hn : x ≠ 0) :
    density a r x * (density a r x * x) = overlap a * density (2 * a) (2 * r) x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · simp [density, gammaPDFReal, not_le.mpr hx]
  · exact (hn hx).elim
  · rw [density_mul_eq_rawBoundary a r hx]
    simp only [density, gammaPDFReal, if_pos hx.le, rawBoundary, overlap]
    rw [show 2 * a - 1 = (a - 1) + a by ring,
      Real.rpow_add hx, Real.mul_rpow zero_le_two hr.le,
      show 2 * a = a + a by ring, Real.rpow_add hr,
      show -(2 * r * x) = -(r * x) + -(r * x) by ring, Real.exp_add]
    have hG := (Real.Gamma_pos_of_pos ha).ne'
    have hG₂ := (Real.Gamma_pos_of_pos (add_pos ha ha)).ne'
    have h₂ := (Real.rpow_pos_of_pos two_pos (a + a)).ne'
    field_simp [hG, hG₂, h₂]

theorem density_overlap_ae (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    (fun x => density a r x * (density a r x * x)) =ᵐ[volume]
      (fun x => overlap a * density (2 * a) (2 * r) x) := by
  have hn : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by simp [ae_iff]
  filter_upwards [hn] with x hx
  exact density_overlap a r ha hr hx

theorem integral_overlap (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    (∫ x, density a r x * x ∂law a r) = overlap a := by
  rw [GammaLaw.integral_density a r ha hr, integral_congr_ae (density_overlap_ae a r ha hr),
    integral_const_mul,
    GammaLaw.integral_density_eq_one _ _ (mul_pos two_pos ha) (mul_pos two_pos hr), mul_one]

theorem overlap_integrable (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    Integrable (fun x => density a r x * x) (law a r) := by
  apply (GammaLaw.integrable_iff_density a r ha hr _).mpr
  rw [integrable_congr (density_overlap_ae a r ha hr)]
  exact (GammaLaw.density_integrable _ _ (mul_pos two_pos ha) (mul_pos two_pos hr)).const_mul (overlap a)

theorem cdf_weighted_first_moment (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    (∫ x, x * cdf (law a r) x ∂law a r) = a / r / 2 + overlap a / r := by
  letI := GammaLaw.probability a r ha hr
  have hi : Integrable (fun x : ℝ => x) (law a r) := GammaLaw.integrable_id a r ha hr
  have hc : Integrable (cdf (law a r)) (law a r) := by
    simpa only [one_mul] using ScalarCDFWeightedIntegral.integrable_mul_cdf (law a r)
      (integrable_const (1 : ℝ))
  have ht : Integrable (fun x => 1 - cdf (law a r) x) (law a r) :=
    (integrable_const (1 : ℝ)).sub hc
  rw [ScalarCDFWeightedIntegral.cdf_weighted_integral_eq_upper (law a r) hi]
  simp_rw [upper_first_moment a r ha hr]
  rw [integral_add (ht.const_mul _) ((overlap_integrable a r ha hr).div_const _),
    integral_const_mul, integral_sub (integrable_const _) hc, integral_const, measureReal_univ_eq_one,
    one_smul, ScalarCDFWeightedIntegral.integral_cdf, integral_div, integral_overlap a r ha hr]
  ring

theorem twice_overlap_eq_inv_beta (a : ℝ) (ha : 0 < a) :
    2 * overlap a = (beta (1 / 2) a)⁻¹ := by
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hg := (Real.Gamma_pos_of_pos ha).ne'
  have hg' := (Real.Gamma_pos_of_pos (by linarith : 0 < 1 / 2 + a)).ne'
  have hp := (Real.rpow_pos_of_pos two_pos (2 * a)).ne'
  have he : (2 : ℝ) ^ (1 - 2 * a) = 2 / 2 ^ (2 * a) := by
    rw [Real.rpow_sub two_pos, Real.rpow_one]
  have h := Real.Gamma_mul_Gamma_add_half a
  rw [he] at h
  rw [overlap, beta, Real.Gamma_one_half_eq, show 1 / 2 + a = a + 1 / 2 by ring]
  field_simp [hπ.ne', hg, hp]
  field_simp [hp] at h
  simp only [mul_comm a (2 : ℝ)] at h
  linear_combination -h

/-- An alternate shifted-shape representation retained for the separate
Scheuerer–Möller module. It is not used to prove the printed formula. -/
theorem score_eq_shifted_cdf (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (y : ℝ) :
    score (law a r) y = y * (2 * cdf (law a r) y - 1) -
      a / r * (2 * cdf (law (a + 1) r) y - 1) - 1 / (r * beta (1 / 2) a) := by
  letI := GammaLaw.probability a r ha hr
  rw [ScalarCRPSTruncatedMoments.score_eq_lower_moment_and_weighted_cdf (law a r)
      (GammaLaw.integrable_id a r ha hr), GammaLaw.first_moment a r ha hr,
    GammaLaw.lower_first_moment a r ha hr, cdf_weighted_first_moment a r ha hr]
  rw [show 1 / (r * beta (1 / 2) a) = (beta (1 / 2) a)⁻¹ / r by ring,
    ← twice_overlap_eq_inv_beta a ha]
  ring

theorem score_eq_density (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (y : ℝ) :
    score (law a r) y = (a / r - y) * (1 - 2 * cdf (law a r) y) +
      2 * y / r * density a r y - 1 / (r * beta (1 / 2) a) := by
  letI := GammaLaw.probability a r ha hr
  rw [ScalarCRPSTruncatedMoments.score_eq_lower_moment_and_weighted_cdf (law a r)
      (GammaLaw.integrable_id a r ha hr), GammaLaw.first_moment a r ha hr,
    lower_first_moment_eq_density a r ha hr, cdf_weighted_first_moment a r ha hr]
  rw [show 1 / (r * beta (1 / 2) a) = (beta (1 / 2) a)⁻¹ / r by ring,
    ← twice_overlap_eq_inv_beta a ha]
  ring

end

end GeoLean.Statistics.GammaCRPS

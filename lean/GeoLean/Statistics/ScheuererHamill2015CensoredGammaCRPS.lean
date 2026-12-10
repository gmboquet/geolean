import GeoLean.Statistics.ScheuererHamill2015CensoredGamma
import GeoLean.Statistics.ScheuererMoellerGammaReference
import GeoLean.Statistics.GammaLowerSquareCDF
import GeoLean.Statistics.EmpiricalCRPSFitting

/-!
# Scheuerer and Hamill (2015), Eqs. (7)–(10)

For nonnegative observations Eq. (10) evaluates the threshold CRPS
of the censored law. The empirical quadratic objective on the
nonnegative half-line differs from the mean CRPS by a constant
depending only on the observations.
-/

namespace GeoLean.Statistics.ScheuererHamill2015CensoredGammaCRPS

open ProbabilityTheory (beta)
open MeasureTheory Set
open ContinuousRankedProbabilityScore (cdf score threshold)
open ScheuererHamill2015CensoredGamma (law)
open EmpiricalCRPSFitting (meanScore)

noncomputable section

/-- The printed expression with unit-scale shape-k CDFs. -/
def equationTenFormula (k θ δ y : ℝ) : ℝ :=
  let c := -δ / θ
  let z := (y - δ) / θ
  let F := fun p x => cdf (GammaLaw.law p 1) x
  θ * z * (2 * F k z - 1) - θ * c * F k c ^ 2 +
    θ * k * (1 + 2 * F k c * F (k + 1) c - F k c ^ 2 - 2 * F (k + 1) z) -
    (θ * k / Real.pi) * beta (1 / 2) (k + 1 / 2) * (1 - F (2 * k) (2 * c))

private theorem beta_normalizer (k θ : ℝ) (hk : 0 < k) (hθ : 0 < θ) :
    1 / (θ⁻¹ * beta (1 / 2) k) = (θ * k / Real.pi) * beta (1 / 2) (k + 1 / 2) := by
  have hr : 0 < θ⁻¹ := inv_pos.mpr hθ
  have h := ScheuererMoellerGammaReference.section_three k θ⁻¹ hk hr 0
  rw [GammaCRPS.score_eq_shifted_cdf k θ⁻¹ hk hr, ScheuererMoellerGammaReference.reference] at h
  have hsym : beta (k + 1 / 2) (1 / 2) = beta (1 / 2) (k + 1 / 2) := by
    unfold beta
    rw [mul_comm (Real.Gamma (k + 1 / 2)), add_comm (k + 1 / 2)]
  rw [hsym] at h
  have he : k / (θ⁻¹ * Real.pi) = θ * k / Real.pi := by
    field_simp [hθ.ne', Real.pi_ne_zero]
  rw [he] at h
  linarith only [h]

theorem equation_ten (k θ δ y : ℝ) (hk : 0 < k) (hθ : 0 < θ) (hy : 0 ≤ y) :
    score (law k θ δ) y = equationTenFormula k θ δ y := by
  have hr : 0 < θ⁻¹ := inv_pos.mpr hθ
  have hk₁ : 0 < k + 1 := by linarith
  have hk₂ : 0 < 2 * k := mul_pos two_pos hk
  have hr₂ : 0 < 2 * θ⁻¹ := mul_pos two_pos hr
  rw [ScheuererHamill2015CensoredGamma.score_eq_uncensored_sub_lower_area k θ δ y hk hθ hy,
    GammaCRPS.score_eq_shifted_cdf k θ⁻¹ hk hr,
    GammaLowerSquareCDF.lower_square_cdf k θ⁻¹ (-δ) hk hr,
    GammaLaw.cdf_eq_unit_rate k θ⁻¹ hk hr (y - δ),
    GammaLaw.cdf_eq_unit_rate (k + 1) θ⁻¹ hk₁ hr (y - δ),
    GammaLaw.cdf_eq_unit_rate k θ⁻¹ hk hr (-δ),
    GammaLaw.cdf_eq_unit_rate (k + 1) θ⁻¹ hk₁ hr (-δ),
    GammaLaw.cdf_eq_unit_rate (2 * k) (2 * θ⁻¹) hk₂ hr₂ (-δ),
    beta_normalizer k θ hk hθ,
    show θ⁻¹ * (y - δ) = (y - δ) / θ by ring,
    show θ⁻¹ * -δ = -δ / θ by ring,
    show 2 * θ⁻¹ * -δ = 2 * (-δ / θ) by ring]
  unfold equationTenFormula
  simp only [div_inv_eq_mul]
  have hz : θ * ((y - δ) / θ) = y - δ := by field_simp
  have hc : θ * (-δ / θ) = -δ := by field_simp
  rw [hz, hc]
  ring

theorem law_integrable_id (k θ δ : ℝ) (hk : 0 < k) (hθ : 0 < θ) :
    Integrable id (law k θ δ) := by
  let G := GammaLaw.law k θ⁻¹
  letI := GammaLaw.probability k θ⁻¹ hk (inv_pos.mpr hθ)
  have hshift : Integrable (fun x => x + δ) G :=
    (GammaLaw.integrable_id k θ⁻¹ hk (inv_pos.mpr hθ)).add (integrable_const δ)
  unfold law LeftCensoredRealLaw.law
  have hc := LeftCensoredRealLaw.coordinate_measurable δ
  apply (integrable_map_measure measurable_id.aestronglyMeasurable hc.aemeasurable).mpr
  apply hshift.norm.mono' (measurable_id.comp hc).aestronglyMeasurable
  filter_upwards with x
  change ‖max 0 (x + δ)‖ ≤ ‖x + δ‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  exact max_le (abs_nonneg _) (le_abs_self _)

theorem mean_crps_sub_empirical_self_eq_quadratic_distance {Sample : Type*}
    [Fintype Sample] [Nonempty Sample] (k θ δ : ℝ) (hk : 0 < k) (hθ : 0 < θ)
    (y : Sample → ℝ) (hy : ∀ i, 0 ≤ y i) :
    let G := SquaredFeatureScore.ensemble y
    meanScore (law k θ δ) y - meanScore G y =
      ∫ t in Ioi (0 : ℝ), (cdf (law k θ δ) t - cdf G t) ^ 2 := by
  dsimp only
  let F := law k θ δ
  let G := SquaredFeatureScore.ensemble y
  letI := GammaLaw.probability k θ⁻¹ hk (inv_pos.mpr hθ)
  haveI : IsProbabilityMeasure F := LeftCensoredRealLaw.law_probability _ _
  letI := ContinuousRankedProbabilityScore.ensemble_probability y
  have hF : Integrable id F := law_integrable_id k θ δ hk hθ
  have hG : Integrable id G := ContinuousRankedProbabilityScore.ensemble_integrable_id y
  have hi := (ContinuousRankedProbabilityScore.cdf_gap_integrable_and_integral F G hF hG).1
  have hz : (∫ t in Iio (0 : ℝ), (cdf F t - cdf G t) ^ 2) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    have hF₀ : cdf F t = 0 := LeftCensoredRealLaw.cdf_of_neg _ δ t ht
    have hG₀ : cdf G t = 0 := by
      change cdf (SquaredFeatureScore.ensemble y) t = 0
      rw [ContinuousRankedProbabilityScore.ensemble_cdf]
      have ht₀ (i : Sample) : threshold (y i) t = 0 := by
        simp [threshold, not_le.mpr ((mem_Iio.mp ht).trans_le (hy i))]
      simp [ht₀]
    norm_num [hF₀, hG₀]
  have hsplit := integral_add_compl (s := Iio (0 : ℝ)) measurableSet_Iio hi
  rw [hz, zero_add, compl_Iio] at hsplit
  change meanScore F y - meanScore G y = ∫ t in Ioi (0 : ℝ), (cdf F t - cdf G t) ^ 2
  rw [EmpiricalCRPSFitting.mean_score_sub_empirical_self F hF y, ← hsplit,
    setIntegral_congr_set Ioi_ae_eq_Ici.symm]

theorem mean_closed_form_sub_empirical_self_eq_quadratic_distance {Sample : Type*}
    [Fintype Sample] [Nonempty Sample] (k θ δ : ℝ) (hk : 0 < k) (hθ : 0 < θ)
    (y : Sample → ℝ) (hy : ∀ i, 0 ≤ y i) :
    let G := SquaredFeatureScore.ensemble y
    (∑ i, equationTenFormula k θ δ (y i)) / Fintype.card Sample - meanScore G y =
      ∫ t in Ioi (0 : ℝ), (cdf (law k θ δ) t - cdf G t) ^ 2 := by
  simp_rw [← equation_ten k θ δ _ hk hθ (hy _)]
  exact mean_crps_sub_empirical_self_eq_quadratic_distance k θ δ hk hθ y hy

end

end GeoLean.Statistics.ScheuererHamill2015CensoredGammaCRPS

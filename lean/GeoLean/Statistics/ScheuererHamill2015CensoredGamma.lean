import GeoLean.Statistics.LeftCensoredRealLaw
import GeoLean.Statistics.GammaCRPS
import GeoLean.Statistics.ScalarCRPSMomentTail

/-!
# Scheuerer and Hamill (2015), Eq. (2) and the censored-gamma score

The shift is the signed δ in the printed CDF. The fitting constraints
on p. 4583 impose δ ≤ 0. The probability of zero is strictly positive
at negative shift and vanishes at nonnegative shift.
-/

namespace GeoLean.Statistics.ScheuererHamill2015CensoredGamma

open MeasureTheory Set
open ContinuousRankedProbabilityScore (cdf score)

noncomputable section

def law (k θ δ : ℝ) : Measure ℝ :=
  LeftCensoredRealLaw.law (GammaLaw.law k θ⁻¹) δ

theorem equation_one_base_moments (m σ : ℝ) (hm : 0 < m) (hσ : 0 < σ) :
    let F := GammaLaw.law (m ^ 2 / σ ^ 2) (σ ^ 2 / m)⁻¹
    (∫ x, x ∂F) = m ∧ (∫ x, (x - m) ^ 2 ∂F) = σ ^ 2 := by
  simpa only [inv_div] using GammaLaw.moments_from_mean_variance m (σ ^ 2) hm (sq_pos_of_pos hσ)

theorem equation_two (k θ δ y : ℝ) (hk : 0 < k) (hθ : 0 < θ) :
    cdf (law k θ δ) y =
      if 0 ≤ y then cdf (GammaLaw.law k 1) ((y - δ) / θ) else 0 := by
  unfold law
  by_cases hy : 0 ≤ y
  · rw [if_pos hy, LeftCensoredRealLaw.cdf_of_nonneg _ δ y hy,
      GammaLaw.cdf_eq_unit_rate k θ⁻¹ hk (inv_pos.mpr hθ), div_eq_mul_inv, mul_comm θ⁻¹]
  · rw [if_neg hy, LeftCensoredRealLaw.cdf_of_neg _ δ y (lt_of_not_ge hy)]

theorem positive_zero_mass_iff_negative_shift (k θ δ : ℝ) (hk : 0 < k) (hθ : 0 < θ) :
    0 < (law k θ δ).real {0} ↔ δ < 0 := by
  rw [law, LeftCensoredRealLaw.mass_at_zero]
  constructor
  · intro h
    by_contra! hd
    rw [GammaLaw.cdf_of_nonpos k θ⁻¹ hk (inv_pos.mpr hθ) (neg_nonpos.mpr hd)] at h
    exact (lt_irrefl 0) h
  · intro hd
    exact GammaLaw.cdf_pos k θ⁻¹ hk (inv_pos.mpr hθ) (neg_pos.mpr hd)

theorem score_eq_uncensored_sub_lower_area (k θ δ y : ℝ) (hk : 0 < k) (hθ : 0 < θ)
    (hy : 0 ≤ y) :
    score (law k θ δ) y = score (GammaLaw.law k θ⁻¹) (y - δ) -
      ∫ x in Iio (-δ), cdf (GammaLaw.law k θ⁻¹) x ^ 2 := by
  let r := θ⁻¹
  have hr : 0 < r := inv_pos.mpr hθ
  letI := GammaLaw.probability k r hk hr
  exact LeftCensoredRealLaw.score_of_nonnegative_observation (GammaLaw.law k r) δ y hy
    (ScalarCRPSMomentTail.integrable_threshold_loss _ (GammaLaw.integrable_sq k r hk hr)
      (fun _ hx => GammaLaw.cdf_of_nonpos k r hk hr hx.le) (y - δ))

end

end GeoLean.Statistics.ScheuererHamill2015CensoredGamma

import GeoLean.Statistics.AffineForecastScores

/-! # Paired forecast scores under a common affine transformation -/

namespace GeoLean.Statistics.PairedAffineInvariance

open GeoLean.Statistics.ForecastEfficiency
open GeoLean.Statistics.AffineForecastScores (affine mean_affine variance_affine)
open scoped BigOperators

variable {Index : Type*} [Fintype Index] [Nonempty Index]

theorem covariance_common_affine (sim obs : Index → ℝ) (gain shift : ℝ) :
    covariance (affine gain shift sim) (affine gain shift obs) = gain ^ 2 * covariance sim obs := by
  rw [covariance, mean_affine, mean_affine, covariance, Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro i _
  simp only [affine]
  ring

omit [Nonempty Index] in
theorem mse_common_affine (sim obs : Index → ℝ) (gain shift : ℝ) :
    mse (affine gain shift sim) (affine gain shift obs) = gain ^ 2 * mse sim obs := by
  rw [mse, mse, Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro i _
  simp only [affine]
  ring

theorem sd_common_affine (x : Index → ℝ) {gain : ℝ} (hg : 0 ≤ gain) (shift : ℝ) :
    standardDeviation (affine gain shift x) = gain * standardDeviation x := by
  unfold standardDeviation
  rw [variance_affine, Real.sqrt_mul (sq_nonneg gain), Real.sqrt_sq hg]

theorem pearson_common_affine (sim obs : Index → ℝ) {gain : ℝ} (hg : 0 < gain)
    (shift : ℝ) : pearson (affine gain shift sim) (affine gain shift obs) = pearson sim obs := by
  rw [pearson, pearson, covariance_common_affine, sd_common_affine _ hg.le,
    sd_common_affine _ hg.le]
  rw [show gain * standardDeviation sim * (gain * standardDeviation obs) =
    gain ^ 2 * (standardDeviation sim * standardDeviation obs) by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero _ hg.ne')

theorem nse_common_affine (sim obs : Index → ℝ) {gain : ℝ} (hg : gain ≠ 0) (shift : ℝ) :
    nse (affine gain shift sim) (affine gain shift obs) = nse sim obs := by
  rw [nse, nse, mse_common_affine, variance_affine, mul_div_mul_left _ _ (pow_ne_zero _ hg)]

/-- The KGE′ variability component, the ratio of coefficients of variation. -/
noncomputable def cvRatio (sim obs : Index → ℝ) : ℝ :=
  mean obs * standardDeviation sim / (standardDeviation obs * mean sim)

/-- KGE′ with the denominator and nonconstant-series guards made explicit. -/
noncomputable def pairedKgePrime (sim obs : Index → ℝ) : Option ℝ := by
  classical
  exact if 0 < standardDeviation sim ∧ 0 < standardDeviation obs ∧
      mean obs ≠ 0 ∧ mean sim ≠ 0 then
    some (kgeComponents (pearson sim obs) (cvRatio sim obs) (mean sim / mean obs))
  else none

theorem pairedKge_common_scale (sim obs : Index → ℝ) {gain : ℝ} (hg : 0 < gain) :
    pairedKge (affine gain 0 sim) (affine gain 0 obs) = pairedKge sim obs := by
  simp only [pairedKge, sd_common_affine _ hg.le, pearson_common_affine _ _ hg,
    mean_affine, add_zero, mul_pos_iff_of_pos_left hg, mul_ne_zero_iff, ne_eq, hg.ne',
    not_false_eq_true, true_and,
    mul_div_mul_left _ _ hg.ne']

theorem pairedKgePrime_common_scale (sim obs : Index → ℝ) {gain : ℝ} (hg : 0 < gain) :
    pairedKgePrime (affine gain 0 sim) (affine gain 0 obs) = pairedKgePrime sim obs := by
  have hcv : cvRatio (affine gain 0 sim) (affine gain 0 obs) = cvRatio sim obs := by
    rw [cvRatio, cvRatio, mean_affine, mean_affine, add_zero, add_zero,
      sd_common_affine _ hg.le, sd_common_affine _ hg.le]
    rw [show gain * mean obs * (gain * standardDeviation sim) =
        gain ^ 2 * (mean obs * standardDeviation sim) by ring,
      show gain * standardDeviation obs * (gain * mean sim) =
        gain ^ 2 * (standardDeviation obs * mean sim) by ring]
    exact mul_div_mul_left _ _ (pow_ne_zero _ hg.ne')
  simp only [pairedKgePrime, sd_common_affine _ hg.le, pearson_common_affine _ _ hg,
    mean_affine, add_zero, mul_pos_iff_of_pos_left hg, mul_ne_zero_iff, ne_eq, hg.ne',
    not_false_eq_true, true_and,
    mul_div_mul_left _ _ hg.ne', hcv]

end GeoLean.Statistics.PairedAffineInvariance

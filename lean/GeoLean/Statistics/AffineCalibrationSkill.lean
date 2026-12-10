import GeoLean.Statistics.EfficiencyOptimization
import GeoLean.Statistics.ExactForecastEfficiency

/-!
# Forecast skill after affine least-squares recalibration

To recalibrate a forecast, regress the observations on the original
forecast and use the fitted observations. The reference in the skill
score remains the same observed mean. All proofs use the finite paired
sample that defines the fit.
-/

namespace GeoLean.Statistics.AffineCalibrationSkill

open ForecastEfficiency PairedLeastSquares
open AffineForecastScores (affine)
open EfficiencyOptimization (gradient_eq_covariance_div_variance)
open scoped BigOperators

variable {Index : Type*} [Fintype Index] [Nonempty Index]

omit [Nonempty Index] in
theorem mse_comm (a b : Index → ℝ) : mse a b = mse b a := by
  unfold mse
  apply Finset.expect_congr rfl
  intro i _
  ring

theorem recalibration_gain (simulation observation : Index → ℝ) :
    nse (fitted simulation observation) observation - nse simulation observation =
      mse (fitted simulation observation) simulation / variance observation := by
  have hsplit : mse simulation observation = mse (fitted simulation observation) simulation +
      mse (fitted simulation observation) observation := by
    simpa only [mse_comm observation simulation, mse_comm observation (fitted simulation observation)]
      using squared_error_partition simulation observation
  unfold nse
  rw [hsplit, add_div]
  ring

theorem forward_fit_gain (simulation observation : Index → ℝ) :
    nse (fitted observation simulation) observation - nse simulation observation =
      mse simulation (fitted observation simulation) / variance observation := by
  unfold nse
  rw [squared_error_partition observation simulation, add_div]
  ring

theorem fitted_mean (predictor response : Index → ℝ) :
    mean (fitted predictor response) = mean response := by
  have h := (normal_equations predictor response).1
  rw [Finset.sum_sub_distrib, sub_eq_zero] at h
  simp only [mean, Fintype.expect_eq_sum_div_card, h]

/-- A biased mean makes the Nash–Sutcliffe gain strictly positive for
the observed-on-simulated fit. -/
theorem recalibration_strictly_improves_of_mean_bias (simulation observation : Index → ℝ)
    (hvar : 0 < variance observation) (hbias : mean simulation ≠ mean observation) :
    nse simulation observation < nse (fitted simulation observation) observation := by
  rw [← sub_pos, recalibration_gain]
  have hn : fitted simulation observation ≠ simulation := by
    intro heq
    exact hbias ((congrArg mean heq.symm).trans (fitted_mean _ _))
  have hpos : 0 < mse (fitted simulation observation) simulation :=
    lt_of_le_of_ne (Finset.expect_nonneg (fun i _ => sq_nonneg
      (fitted simulation observation i - simulation i)))
      (Ne.symm ((ExactForecastEfficiency.mse_eq_zero_iff _ _).not.2 hn))
  exact div_pos hpos hvar

theorem fitted_of_affine (predictor : Index → ℝ) (gain bias : ℝ) :
    fitted predictor (affine gain bias predictor) = affine gain bias predictor := by
  have h := minimizes_squared_loss predictor (affine gain bias predictor) bias gain
  have hsum : (∑ i, (affine gain bias predictor i - (bias + gain * predictor i)) ^ 2) = 0 := by
    simp [affine, add_comm]
  rw [hsum] at h
  have hzero : mse (affine gain bias predictor) (fitted predictor (affine gain bias predictor)) = 0 := by
    unfold mse
    rw [Fintype.expect_eq_sum_div_card]
    rw [le_antisymm h (Finset.sum_nonneg fun i _ => sq_nonneg _), zero_div]
  exact ((ExactForecastEfficiency.mse_eq_zero_iff _ _).1 hzero).symm

omit [Nonempty Index] in
theorem fitted_residual_mse (predictor response : Index → ℝ) :
    let g := gradient predictor response
    mse (fitted predictor response) response =
      variance response - 2 * g * covariance predictor response + g ^ 2 * variance predictor := by
  let g := gradient predictor response
  calc
    _ = 𝔼 i, ((response i - mean response) ^ 2 -
          2 * g * ((predictor i - mean predictor) * (response i - mean response)) +
          g ^ 2 * (predictor i - mean predictor) ^ 2) := by
      unfold mse
      apply Finset.expect_congr rfl
      intro i _
      unfold fitted centered g
      ring
    _ = _ := by
      simp only [Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.mul_expect]
      rfl

/-- With a fitted intercept and nonzero sample variances, the
observed-on-simulated regression's coefficient is squared Pearson correlation. -/
theorem coefficient_eq_pearson_sq (simulation observation : Index → ℝ)
    (hs : 0 < variance simulation) (ho : 0 < variance observation) :
    nse (fitted simulation observation) observation = pearson simulation observation ^ 2 := by
  rw [nse, fitted_residual_mse]
  rw [gradient_eq_covariance_div_variance, pearson]
  simp only [div_pow, mul_pow, standardDeviation, Real.sq_sqrt hs.le, Real.sq_sqrt ho.le]
  field_simp [hs.ne', ho.ne']
  ring

end GeoLean.Statistics.AffineCalibrationSkill

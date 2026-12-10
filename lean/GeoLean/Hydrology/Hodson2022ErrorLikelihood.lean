import GeoLean.Hydrology.RobesonWillmott2023MAE
import GeoLean.Statistics.LogRatioResidual
import GeoLean.Statistics.PosteriorRanking
import GeoLean.Statistics.ProductErrorLikelihood

/-!
# Hodson (2022), error metrics and conditional likelihood

DOI `10.5194/gmd-15-5481-2022`, pp. 5481–5485. The sample is nonempty;
the compared predictions share the same observations and positive scale.
Conditional factorization is stated explicitly when connecting data and a
candidate model to a likelihood.
-/

namespace GeoLean.Hydrology.Hodson2022ErrorLikelihood

open GeoLean.Statistics.ForecastEfficiency (mean mse)
open GeoLean.Hydrology.RobesonWillmott2023MAE (mae rmse)
open GeoLean.Statistics.ProductErrorLikelihood
open GeoLean.Statistics.PosteriorRanking
open scoped BigOperators

variable {Index Model : Type*} [Fintype Index]

section NonemptySample

variable [Nonempty Index]

/-- Equations (1), (10) and (11) with conditionally iid Gaussian residuals
and one fixed scale. The weak order equivalences also retain ties. -/
theorem gaussian_le_iff_mse_rmse {sigma : ℝ} (hs : 0 < sigma)
    (observed first second : Index → ℝ) :
    (gaussian sigma (fun i => observed i - first i) ≤
        gaussian sigma (fun i => observed i - second i) ↔
      mse second observed ≤ mse first observed) ∧
    (gaussian sigma (fun i => observed i - first i) ≤
        gaussian sigma (fun i => observed i - second i) ↔
      rmse observed second ≤ rmse observed first) := by
  have hrate : 0 < 1 / (2 * sigma ^ 2) := by positivity
  have hcard : 0 < (Fintype.card Index : ℝ) := by exact_mod_cast Fintype.card_pos
  have hrank : gaussian sigma (fun i => observed i - first i) ≤
      gaussian sigma (fun i => observed i - second i) ↔
        mse second observed ≤ mse first observed := by
    unfold gaussian mse
    rw [joint_le_iff (gaussianNormalization_pos hs) hrate, Fintype.expect_eq_sum_div_card,
      Fintype.expect_eq_sum_div_card, div_le_div_iff_of_pos_right hcard]
    simp only [sub_sq_comm (observed _) (second _), sub_sq_comm (observed _) (first _)]
  have hmse : 0 ≤ mse first observed := by
    rw [mse, Fintype.expect_eq_sum_div_card]
    positivity
  exact ⟨hrank, hrank.trans (Real.sqrt_le_sqrt_iff hmse).symm⟩

/-- Equations (2), (13) and (14) with conditionally iid Laplace residuals
and one fixed scale. -/
theorem laplace_le_iff_mae {scale : ℝ} (hs : 0 < scale)
    (observed first second : Index → ℝ) :
    laplace scale (fun i => observed i - first i) ≤
        laplace scale (fun i => observed i - second i) ↔
      mae observed second ≤ mae observed first := by
  have hnormalization : 0 < 1 / (2 * scale) := by positivity
  have hrate : 0 < 1 / scale := by positivity
  have hcard : 0 < (Fintype.card Index : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold laplace mae mean
  rw [joint_le_iff hnormalization hrate, Fintype.expect_eq_sum_div_card,
    Fintype.expect_eq_sum_div_card, div_le_div_iff_of_pos_right hcard]
  simp only [abs_sub_comm (observed _) (second _), abs_sub_comm (observed _) (first _)]

/-- Sections 2–3. The conditional sample likelihood is the Gaussian
density product. The prior and evidence are the source's flat-prior regime. -/
theorem gaussian_posterior_le_iff_rmse {sigma : ℝ} (hs : 0 < sigma)
    (observed : Index → ℝ) (prediction : Model → Index → ℝ)
    (prior likelihood posterior : Model → ℝ) {evidence height : ℝ}
    (he : 0 < evidence) (hh : 0 < height) (flat : ∀ m, prior m = height)
    (update : IsBayesUpdate prior likelihood posterior evidence)
    (factorized : ∀ m, likelihood m = ∏ i,
      ProbabilityTheory.gaussianPDFReal (prediction m i) ⟨sigma ^ 2, sq_nonneg sigma⟩
        (observed i)) (first second : Model) :
    posterior first ≤ posterior second ↔
      rmse observed (prediction second) ≤ rmse observed (prediction first) := by
  rw [posterior_le_iff_of_flat_prior he hh flat update, factorized first, factorized second,
    ← gaussian_eq_density_product, ← gaussian_eq_density_product]
  exact (gaussian_le_iff_mse_rmse hs observed (prediction first) (prediction second)).2

/-- Sections 2 and 4. The conditional sample likelihood is the Laplace
density product, under the same flat-prior regime. -/
theorem laplace_posterior_le_iff_mae {scale : ℝ} (hs : 0 < scale)
    (observed : Index → ℝ) (prediction : Model → Index → ℝ)
    (prior likelihood posterior : Model → ℝ) {evidence height : ℝ}
    (he : 0 < evidence) (hh : 0 < height) (flat : ∀ m, prior m = height)
    (update : IsBayesUpdate prior likelihood posterior evidence)
    (factorized : ∀ m, likelihood m = ∏ i, laplaceDensity scale (observed i - prediction m i))
    (first second : Model) :
    posterior first ≤ posterior second ↔
      mae observed (prediction second) ≤ mae observed (prediction first) := by
  rw [posterior_le_iff_of_flat_prior he hh flat update, factorized first, factorized second,
    ← laplace_eq_density_product, ← laplace_eq_density_product]
  exact laplace_le_iff_mae hs observed (prediction first) (prediction second)

end NonemptySample

/-- Section 5.3, the proportional-error example on positive data. -/
theorem log_streamflow_example :
    Real.log 1 - Real.log (1 / 1000) = Real.log 1000 - Real.log 1 := by
  convert GeoLean.Statistics.LogRatioResidual.log_residual_mul
    (observed := 1 / 1000) (predicted := 1) (units := 1000)
    (by norm_num) (by norm_num) (by norm_num) |>.symm using 2 <;> norm_num

/-- The single common normalization factor printed in Eqs. (8) and (9). -/
noncomputable def printedGaussian (sigma : ℝ) (residual : Index → ℝ) : ℝ :=
  gaussianNormalization sigma * ∏ i, Real.exp (-(1 / (2 * sigma ^ 2) * residual i ^ 2))

/-- At fixed positive scale the missing factor is constant across candidates. -/
theorem printed_gaussian_le_iff {sigma : ℝ} (hs : 0 < sigma) (first second : Index → ℝ) :
    printedGaussian sigma first ≤ printedGaussian sigma second ↔
      gaussian sigma first ≤ gaussian sigma second := by
  have hn := gaussianNormalization_pos hs
  have expand (residual : Index → ℝ) : printedGaussian sigma residual =
      gaussianNormalization sigma * Real.exp (-(1 / (2 * sigma ^ 2) * ∑ i, residual i ^ 2)) := by
    rw [printedGaussian, ← Real.exp_sum, Finset.sum_neg_distrib, Finset.mul_sum]
  rw [expand first, expand second, gaussian, gaussian, joint_eq, joint_eq,
    mul_le_mul_iff_right₀ hn, mul_le_mul_iff_right₀ (pow_pos hn _)]

/-- Two exact hits already distinguish the printed Gaussian likelihood
from the normalized product at standard deviation one. -/
theorem printed_gaussian_counterexample :
    printedGaussian 1 (fun _ : Fin 2 => 0) ≠ gaussian 1 (fun _ : Fin 2 => 0) := by
  simp [printedGaussian, gaussian, joint_eq]
  have hn := gaussianNormalization_pos (sigma := 1) zero_lt_one
  have hπ : 1 < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hroot : 1 < Real.sqrt (2 * Real.pi * (1 : ℝ) ^ 2) := by
    rw [one_pow, mul_one, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hπ
  have hlt : gaussianNormalization 1 < 1 := by
    unfold gaussianNormalization
    simpa using (inv_lt_inv₀ (zero_lt_one.trans hroot) (zero_lt_one : (0 : ℝ) < 1)).2 hroot
  nlinarith [mul_pos hn (sub_pos.mpr hlt)]

/-- Equation (12) is the density of one hit. At unit scale it cannot
equal the joint likelihood for two hits, as used in Eq. (13). -/
theorem printed_laplace_counterexample :
    laplaceDensity 1 0 = 1 / 2 ∧ laplace 1 (fun _ : Fin 2 => 0) = 1 / 4 := by
  norm_num [laplaceDensity, laplace, joint_eq]

/-- Reading Eq. (12) as a single indexed observation can reverse the
ranking from Eq. (13), even with a common scale and two observations. -/
theorem printed_laplace_rank_reversal :
    let first : Fin 2 → ℝ := fun i => if i = 0 then 0 else 2
    let second : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
    laplaceDensity 1 (second 0) < laplaceDensity 1 (first 0) ∧
      laplace 1 first < laplace 1 second := by
  dsimp
  simp only [laplaceDensity, laplace, joint_eq, Fin.sum_univ_two, Fintype.card_fin]
  norm_num [Real.exp_zero, Real.exp_lt_exp, abs_of_nonneg]

end GeoLean.Hydrology.Hodson2022ErrorLikelihood

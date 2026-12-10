import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Finite products of error densities

The product likelihood represents conditional independence of the sampled
errors. Positivity and a common fixed scale suffice for the ranking results.
-/

namespace GeoLean.Statistics.ProductErrorLikelihood

open scoped BigOperators

variable {Index : Type*} [Fintype Index]

noncomputable def joint (normalization rate : ℝ) (loss : Index → ℝ) : ℝ :=
  ∏ i, normalization * Real.exp (-(rate * loss i))

theorem joint_eq (normalization rate : ℝ) (loss : Index → ℝ) :
    joint normalization rate loss =
      normalization ^ Fintype.card Index * Real.exp (-(rate * ∑ i, loss i)) := by
  simp only [joint, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← Real.exp_sum, Finset.sum_neg_distrib, Finset.mul_sum]

theorem joint_pos {normalization : ℝ} (hn : 0 < normalization)
    (rate : ℝ) (loss : Index → ℝ) : 0 < joint normalization rate loss := by
  rw [joint_eq]
  positivity

theorem log_joint {normalization : ℝ} (hn : 0 < normalization)
    (rate : ℝ) (loss : Index → ℝ) :
    Real.log (joint normalization rate loss) =
      (Fintype.card Index : ℝ) * Real.log normalization - rate * ∑ i, loss i := by
  rw [joint_eq, Real.log_mul (pow_ne_zero _ hn.ne') (Real.exp_ne_zero _),
    Real.log_pow, Real.log_exp]
  ring

theorem joint_le_iff {normalization rate : ℝ} (hn : 0 < normalization)
    (hr : 0 < rate) (first second : Index → ℝ) :
    joint normalization rate first ≤ joint normalization rate second ↔
      (∑ i, second i) ≤ ∑ i, first i := by
  rw [joint_eq, joint_eq, mul_le_mul_iff_right₀ (pow_pos hn _), Real.exp_le_exp,
    neg_le_neg_iff, mul_le_mul_iff_right₀ hr]

noncomputable def gaussianNormalization (sigma : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * sigma ^ 2))⁻¹

theorem gaussianNormalization_pos {sigma : ℝ} (hs : 0 < sigma) :
    0 < gaussianNormalization sigma := by
  have hpi := Real.pi_pos
  unfold gaussianNormalization
  positivity

noncomputable def gaussian (sigma : ℝ) (residual : Index → ℝ) : ℝ :=
  joint (gaussianNormalization sigma) (1 / (2 * sigma ^ 2)) (fun i => residual i ^ 2)

theorem gaussian_eq_density_product (sigma : ℝ) (observed predicted : Index → ℝ) :
    gaussian sigma (fun i => observed i - predicted i) =
      ∏ i, ProbabilityTheory.gaussianPDFReal (predicted i) ⟨sigma ^ 2, sq_nonneg sigma⟩
        (observed i) := by
  simp only [gaussian, joint, gaussianNormalization, ProbabilityTheory.gaussianPDFReal_def,
    NNReal.coe_mk, neg_div, div_mul_eq_mul_div, one_mul]

theorem log_gaussian {sigma : ℝ} (hs : 0 < sigma) (residual : Index → ℝ) :
    Real.log (gaussian sigma residual) =
      -(Fintype.card Index : ℝ) * Real.log sigma -
        (Fintype.card Index : ℝ) / 2 * Real.log (2 * Real.pi) -
        1 / (2 * sigma ^ 2) * ∑ i, residual i ^ 2 := by
  have hbase : (0 : ℝ) < 2 * Real.pi := by positivity
  have hrad : 0 ≤ 2 * Real.pi * sigma ^ 2 := by positivity
  rw [gaussian, log_joint (gaussianNormalization_pos hs), gaussianNormalization, Real.log_inv,
    Real.log_sqrt hrad, Real.log_mul hbase.ne' (pow_ne_zero _ hs.ne'), Real.log_pow]
  push_cast
  ring

noncomputable def laplaceDensity (scale residual : ℝ) : ℝ :=
  (1 / (2 * scale)) * Real.exp (-|residual| / scale)

noncomputable def laplace (scale : ℝ) (residual : Index → ℝ) : ℝ :=
  joint (1 / (2 * scale)) (1 / scale) (fun i => |residual i|)

theorem laplace_eq_density_product (scale : ℝ) (residual : Index → ℝ) :
    laplace scale residual = ∏ i, laplaceDensity scale (residual i) := by
  simp only [laplace, joint, laplaceDensity, div_mul_eq_mul_div, one_mul, neg_div]

theorem log_laplace {scale : ℝ} (hs : 0 < scale) (residual : Index → ℝ) :
    Real.log (laplace scale residual) =
      -(Fintype.card Index : ℝ) * Real.log (2 * scale) -
        1 / scale * ∑ i, |residual i| := by
  have hnormalization : 0 < 1 / (2 * scale) := by positivity
  rw [laplace, log_joint hnormalization, one_div, Real.log_inv]
  ring

end GeoLean.Statistics.ProductErrorLikelihood

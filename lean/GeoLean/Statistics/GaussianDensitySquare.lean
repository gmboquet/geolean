import GeoLean.Statistics.TruncatedGaussianLaw

/-!
# The square of a Gaussian density

Squaring a centered or shifted Gaussian density halves its variance.
The explicit normalizing coefficient yields a Gaussian upper-tail
formula for the truncated integral of the density against its own law.
-/

namespace GeoLean.Statistics.GaussianDensitySquare

open MeasureTheory ProbabilityTheory Set
open TruncatedGaussianLaw (tail)
open scoped NNReal

noncomputable section

theorem density_mul_self (m x : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    gaussianPDFReal m v x * gaussianPDFReal m v x =
      (2 * √(Real.pi * (v : ℝ)))⁻¹ * gaussianPDFReal m (v / 2) x := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have hroot : √(2 * Real.pi * (v : ℝ)) = √2 * √(Real.pi * (v : ℝ)) := by
    rw [mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hhalf : 2 * Real.pi * ((v / 2 : ℝ≥0) : ℝ) = Real.pi * (v : ℝ) := by
    push_cast
    ring
  have hnorm : (√(2 : ℝ))⁻¹ * (√2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv_rev, ← pow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hex : -(x - m) ^ 2 / (2 * (v : ℝ)) + -(x - m) ^ 2 / (2 * (v : ℝ)) =
      -(x - m) ^ 2 / (2 * ((v / 2 : ℝ≥0) : ℝ)) := by
    push_cast
    field_simp
    ring
  simp only [gaussianPDFReal_def, hroot, hhalf, mul_inv_rev]
  calc
    _ = ((√(2 : ℝ))⁻¹ * (√2)⁻¹) * ((√(Real.pi * (v : ℝ)))⁻¹ * (√(Real.pi * (v : ℝ)))⁻¹) *
        (Real.exp (-(x - m) ^ 2 / (2 * (v : ℝ))) *
          Real.exp (-(x - m) ^ 2 / (2 * (v : ℝ)))) := by ring
    _ = _ := by rw [hnorm, ← Real.exp_add, hex]; ring

theorem integral_density_upper (m a : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    (∫ x in Ioi a, gaussianPDFReal m v x ∂gaussianReal m v) =
      (2 * √(Real.pi * (v : ℝ)))⁻¹ * tail m (v / 2) a := by
  have hh : v / 2 ≠ 0 := div_ne_zero hv (by norm_num)
  have he :
      (∫ x in Ioi a, gaussianPDFReal m (v / 2) x) = tail m (v / 2) a := by
    rw [tail, Measure.real, gaussianReal_apply_eq_integral _ hh,
      ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  rw [gaussianReal_of_var_ne_zero _ hv, setIntegral_withDensity_eq_setIntegral_toReal_smul
    (measurable_gaussianPDF m v) (ae_of_all _ fun _ => gaussianPDF_lt_top) _ measurableSet_Ioi]
  simp only [toReal_gaussianPDF, smul_eq_mul, density_mul_self m _ v hv,
    integral_const_mul, he]

end

end GeoLean.Statistics.GaussianDensitySquare

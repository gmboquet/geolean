import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Exponential tilting of a real Gaussian

Completing the square shifts the mean by the tilt parameter times the
variance. The weighted integral identity extends to a point mass when
the variance is zero.
-/

namespace GeoLean.Statistics.GaussianExponentialTilt

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

theorem density_tilt (m t x : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    gaussianPDFReal m v x * Real.exp (t * x) =
      Real.exp (m * t + (v : ℝ) * t ^ 2 / 2) *
        gaussianPDFReal (m + t * (v : ℝ)) v x := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have hexponent : -(x - m) ^ 2 / (2 * (v : ℝ)) + t * x =
      m * t + (v : ℝ) * t ^ 2 / 2 - (x - (m + t * (v : ℝ))) ^ 2 / (2 * (v : ℝ)) := by
    field_simp
    ring
  simp only [gaussianPDFReal_def]
  rw [mul_assoc, ← Real.exp_add, mul_left_comm (Real.exp (m * t + (v : ℝ) * t ^ 2 / 2)),
    ← Real.exp_add, hexponent, sub_eq_add_neg (m * t + (v : ℝ) * t ^ 2 / 2), neg_div]

theorem integral_exp_mul (m t : ℝ) (v : ℝ≥0) (f : ℝ → ℝ) :
    (∫ x, Real.exp (t * x) * f x ∂gaussianReal m v) =
      Real.exp (m * t + (v : ℝ) * t ^ 2 / 2) * ∫ x, f x ∂gaussianReal (m + t * (v : ℝ)) v := by
  by_cases hv : v = 0
  · simp [hv, integral_dirac, mul_comm m t]
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv,
    ← integral_const_mul]
  simp only [smul_eq_mul, ← mul_assoc, density_tilt m t _ v hv]

end

end GeoLean.Statistics.GaussianExponentialTilt

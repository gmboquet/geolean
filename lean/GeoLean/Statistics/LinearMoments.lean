import Mathlib.Data.Matrix.Mul
import Mathlib.Probability.Moments.Covariance

/-! Mean and covariance propagation through real matrix maps. -/

open MeasureTheory ProbabilityTheory

namespace GeoLean.Statistics.LinearMoments

variable {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem mean_mulVec (A : Matrix κ ι ℝ) (X : Ω → ι → ℝ)
    (hX : ∀ i, Integrable (fun ω ↦ X ω i) μ) (r : κ) :
    (∫ ω, (A.mulVec (X ω)) r ∂μ) = (A.mulVec (fun i ↦ ∫ ω, X ω i ∂μ)) r := by
  simp only [Matrix.mulVec, dotProduct]
  rw [integral_finset_sum Finset.univ (fun i _ ↦ (hX i).const_mul (A r i))]
  simp only [integral_const_mul]

theorem covariance_mulVec (A : Matrix κ ι ℝ) (X : Ω → ι → ℝ)
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) (r s : κ) :
    cov[fun ω ↦ (A.mulVec (X ω)) r, fun ω ↦ (A.mulVec (X ω)) s; μ] =
      (A * (Matrix.of fun i j ↦ cov[fun ω ↦ X ω i, fun ω ↦ X ω j; μ]) * A.transpose) r s := by
  simp only [Matrix.mulVec, dotProduct]
  rw [covariance_fun_sum_fun_sum (fun i ↦ (hX i).const_mul (A r i))
    (fun j ↦ (hX j).const_mul (A s j))]
  simp only [covariance_mul_left, covariance_mul_right, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (A s j)]
  exact mul_assoc _ _ _

end GeoLean.Statistics.LinearMoments

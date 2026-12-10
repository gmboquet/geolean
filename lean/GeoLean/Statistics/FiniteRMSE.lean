import GeoLean.Statistics.ForecastEfficiency
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# RMSE of paired residuals

The cross term in a summed or differenced residual is a deterministic
finite average. Its magnitude is bounded by the product of the two
root mean squares without a stochastic independence hypothesis.
-/

namespace GeoLean.Statistics.FiniteRMSE

open ForecastEfficiency (mse)
open scoped BigOperators

variable {Index : Type*} [Fintype Index]

noncomputable section

def rms (err : Index → ℝ) : ℝ := Real.sqrt (𝔼 i, (err i)^2)

theorem rmse_eq_rms (est obs : Index → ℝ) :
    Real.sqrt (mse est obs) = rms (fun i => est i - obs i) := rfl

theorem mean_square_nonneg (err : Index → ℝ) : 0 ≤ 𝔼 i, (err i)^2 :=
  Finset.expect_nonneg (fun _ _ => sq_nonneg _)

theorem mean_square_add (e f : Index → ℝ) :
    (𝔼 i, (e i + f i)^2) = (𝔼 i, (e i)^2) + (𝔼 i, (f i)^2) + 2 * (𝔼 i, e i * f i) := by
  calc
    _ = 𝔼 i, ((e i)^2 + (f i)^2 + 2 * (e i * f i)) := by
      apply Finset.expect_congr rfl
      intro i _
      ring
    _ = _ := by rw [Finset.expect_add_distrib, Finset.expect_add_distrib, Finset.mul_expect]

theorem mean_square_sub (e f : Index → ℝ) :
    (𝔼 i, (e i - f i)^2) = (𝔼 i, (e i)^2) + (𝔼 i, (f i)^2) - 2 * (𝔼 i, e i * f i) := by
  calc
    _ = 𝔼 i, ((e i)^2 + (f i)^2 - 2 * (e i * f i)) := by
      apply Finset.expect_congr rfl
      intro i _
      ring
    _ = _ := by rw [Finset.expect_sub_distrib, Finset.expect_add_distrib, Finset.mul_expect]

theorem rms_add_le (e f : Index → ℝ) : rms (fun i => e i + f i) ≤ rms e + rms f := by
  have he := mean_square_nonneg e
  have hf := mean_square_nonneg f
  have hcross : (𝔼 i, e i * f i) ≤ rms e * rms f := by
    rw [rms, rms, ← Real.sqrt_mul he]
    exact Real.le_sqrt_of_sq_le (Finset.expect_mul_sq_le_sq_mul_sq Finset.univ e f)
  have hnonneg : 0 ≤ rms e + rms f := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [rms, mean_square_add, Real.sqrt_le_left hnonneg]
  have hesq : (rms e)^2 = 𝔼 i, (e i)^2 := Real.sq_sqrt he
  have hfsq : (rms f)^2 = 𝔼 i, (f i)^2 := Real.sq_sqrt hf
  nlinarith only [hesq, hfsq, hcross]

theorem rms_neg (e : Index → ℝ) : rms (fun i => -(e i)) = rms e := by
  simp [rms]

theorem rms_sub_le (e f : Index → ℝ) : rms (fun i => e i - f i) ≤ rms e + rms f := by
  simpa only [sub_eq_add_neg, rms_neg] using rms_add_le e (fun i => -(f i))

end

end GeoLean.Statistics.FiniteRMSE

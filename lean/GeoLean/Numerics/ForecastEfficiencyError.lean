import GeoLean.Statistics.ForecastEfficiency
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Score error from a perturbed forecast

The verification record and its variance are fixed. The forecast is
allowed a uniform error, such as a bound from discretization or from
numeric production of the simulated series. The verification denominator
must be strictly positive.
-/

namespace GeoLean.Numerics.ForecastEfficiencyError

open GeoLean.Statistics.ForecastEfficiency
open scoped BigOperators

variable {Index : Type*} [Fintype Index] [Nonempty Index]

theorem abs_mse_sub_le (approximation simulation observation : Index → ℝ)
    (error residualBound : ℝ) (herror : 0 ≤ error)
    (happrox : ∀ i, |approximation i - simulation i| ≤ error)
    (hresidual : ∀ i, |simulation i - observation i| ≤ residualBound) :
    |mse approximation observation - mse simulation observation| ≤
      error * (2 * residualBound + error) := by
  let deviation (i : Index) :=
    (approximation i - observation i)^2 - (simulation i - observation i)^2
  have hpoint (i : Index) : |deviation i| ≤ error * (2 * residualBound + error) := by
    have hfactor : deviation i =
        (approximation i - simulation i) *
          (2 * (simulation i - observation i) + (approximation i - simulation i)) := by
      dsimp only [deviation]
      ring
    have hterm :
        |2 * (simulation i - observation i) + (approximation i - simulation i)| ≤
          2 * residualBound + error := by
      calc
        _ ≤ |2 * (simulation i - observation i)| + |approximation i - simulation i| :=
          abs_add_le _ _
        _ ≤ _ := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          linarith [hresidual i, happrox i]
    rw [hfactor, abs_mul]
    exact mul_le_mul (happrox i) hterm (abs_nonneg _) herror
  have hdiff : mse approximation observation - mse simulation observation =
      𝔼 i, deviation i := by
    unfold mse deviation
    rw [Finset.expect_sub_distrib]
  rw [hdiff]
  calc
    _ ≤ 𝔼 i, |deviation i| := Finset.abs_expect_le _ _
    _ ≤ 𝔼 _i : Index, error * (2 * residualBound + error) :=
      Finset.expect_le_expect (fun i _ => hpoint i)
    _ = _ := Fintype.expect_const _

/-- Bound the NSE error using the same record and a certified bound on the
forecast perturbation. The factor exposes amplification at low variance. -/
theorem abs_nse_sub_le (approximation simulation observation : Index → ℝ)
    (error residualBound : ℝ) (herror : 0 ≤ error)
    (happrox : ∀ i, |approximation i - simulation i| ≤ error)
    (hresidual : ∀ i, |simulation i - observation i| ≤ residualBound)
    (hvariance : 0 < variance observation) :
    |nse approximation observation - nse simulation observation| ≤
      error * (2 * residualBound + error) / variance observation := by
  have hdiff : nse approximation observation - nse simulation observation =
      -(mse approximation observation - mse simulation observation) / variance observation := by
    unfold nse
    ring
  rw [hdiff, abs_div, abs_neg, abs_of_pos hvariance]
  exact div_le_div_of_nonneg_right
    (abs_mse_sub_le approximation simulation observation error residualBound
      herror happrox hresidual) hvariance.le

#print axioms abs_mse_sub_le
#print axioms abs_nse_sub_le

end GeoLean.Numerics.ForecastEfficiencyError

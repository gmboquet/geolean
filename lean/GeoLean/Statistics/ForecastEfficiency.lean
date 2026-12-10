import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-!
# Moment identities for paired model evaluation

Each index is a paired observation and simulation with equal weight.
The expectation is Mathlib's finite average. The moment decomposition is
deterministic and applies without a probability model for the time series.
-/

namespace GeoLean.Statistics.ForecastEfficiency

open scoped BigOperators

variable {Index : Type*} [Fintype Index]

noncomputable def mean (values : Index → ℝ) : ℝ := 𝔼 i, values i

noncomputable def variance (values : Index → ℝ) : ℝ :=
  𝔼 i, (values i - mean values)^2

noncomputable def covariance (x y : Index → ℝ) : ℝ :=
  𝔼 i, (x i - mean x) * (y i - mean y)

noncomputable def mse (simulation observation : Index → ℝ) : ℝ :=
  𝔼 i, (simulation i - observation i)^2

noncomputable def standardDeviation (values : Index → ℝ) : ℝ :=
  Real.sqrt (variance values)

/-- Pearson correlation on the domain where both standard deviations are
positive. A paper using an extension to a constant series must supply
that convention explicitly. -/
noncomputable def pearson (x y : Index → ℝ) : ℝ :=
  covariance x y / (standardDeviation x * standardDeviation y)

noncomputable def nse (simulation observation : Index → ℝ) : ℝ :=
  1 - mse simulation observation / variance observation

noncomputable def kgeComponents (correlation variabilityRatio meanRatio : ℝ) : ℝ :=
  1 - Real.sqrt ((correlation - 1)^2 + (variabilityRatio - 1)^2 + (meanRatio - 1)^2)

/-- The original unweighted KGE is defined only when Pearson correlation
and both ratios are defined. A separate benchmark can use an explicit
correlation convention via `kgeComponents`. -/
noncomputable def pairedKge (simulation observation : Index → ℝ) : Option ℝ := by
  classical
  exact if 0 < standardDeviation simulation ∧ 0 < standardDeviation observation ∧
      mean observation ≠ 0 then
    some (kgeComponents (pearson simulation observation)
      (standardDeviation simulation / standardDeviation observation)
      (mean simulation / mean observation))
  else none

theorem sum_centered (values : Index → ℝ) :
    (∑ i, (values i - mean values)) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  simp [mean]

theorem mse_decomposition [Nonempty Index] (simulation observation : Index → ℝ) :
    mse simulation observation = variance simulation + variance observation -
      2 * covariance simulation observation + (mean simulation - mean observation)^2 := by
  let s := mean simulation
  let o := mean observation
  have centered (v : Index → ℝ) : (𝔼 i, (v i - mean v)) = 0 := by
    rw [Fintype.expect_eq_sum_div_card, sum_centered, zero_div]
  have hdifference : (𝔼 i, (simulation i - s - (observation i - o))) = 0 := by
    rw [Finset.expect_sub_distrib, centered simulation, centered observation, sub_self]
  calc
    _ = 𝔼 i, ((simulation i - s)^2 + (observation i - o)^2 -
          2 * ((simulation i - s) * (observation i - o)) +
          (s - o)^2 + 2 * (s - o) * (simulation i - s - (observation i - o))) := by
        unfold mse
        apply Finset.expect_congr rfl
        intro i _
        ring
    _ = _ := by
      simp only [Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.mul_expect,
        hdifference, mul_zero, add_zero, Fintype.expect_const]
      rfl

/-- The moment-ratio form of NSE from the same finite record as the
sum-of-squares definition. -/
theorem nse_eq_moment_ratios [Nonempty Index] (simulation observation : Index → ℝ)
    (hvarianceSimulation : 0 < variance simulation) (hvarianceObservation : 0 < variance observation)
    (hmean : mean observation ≠ 0) :
    let variability := standardDeviation simulation / standardDeviation observation
    let meanRatio := mean simulation / mean observation
    let coefficientVariation := standardDeviation observation / mean observation
    nse simulation observation =
      2 * variability * pearson simulation observation - variability^2 -
        (meanRatio - 1)^2 / coefficientVariation^2 := by
  have hs : 0 < standardDeviation simulation := Real.sqrt_pos.2 hvarianceSimulation
  have ho : 0 < standardDeviation observation := Real.sqrt_pos.2 hvarianceObservation
  have hsSquare : standardDeviation simulation ^ 2 = variance simulation :=
    Real.sq_sqrt hvarianceSimulation.le
  have hoSquare : standardDeviation observation ^ 2 = variance observation :=
    Real.sq_sqrt hvarianceObservation.le
  dsimp only
  rw [nse, mse_decomposition, ← hsSquare, ← hoSquare, pearson]
  field_simp [hs.ne', ho.ne', hmean]
  ring

theorem mean_flow_nse [Nonempty Index] (observation : Index → ℝ)
    (hvariance : variance observation ≠ 0) :
    nse (fun _ => mean observation) observation = 0 := by
  have h : mse (fun _ => mean observation) observation = variance observation := by
    unfold mse variance
    apply Finset.expect_congr rfl
    intro i _
    ring
  rw [nse, h, div_self hvariance, sub_self]

theorem mean_constant [Nonempty Index] (v : ℝ) :
    mean (fun _ : Index => v) = v := Fintype.expect_const v

theorem variance_constant [Nonempty Index] (v : ℝ) :
    variance (fun _ : Index => v) = 0 := by
  simp [variance, mean_constant]

#print axioms mse_decomposition
#print axioms nse_eq_moment_ratios
#print axioms mean_flow_nse

end GeoLean.Statistics.ForecastEfficiency

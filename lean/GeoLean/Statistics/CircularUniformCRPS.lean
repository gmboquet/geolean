import GeoLean.Statistics.CircularCRPS
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exact circular CRPS of the uniform law

The normalized Haar law on `AddCircle (2π)` is the uniform probability law.
Its mean angular distance is computed from the quotient fundamental domain
`[-π, π]`, not inferred from a real-line CDF.  This proves the exact value
`π/4` stated after Grimit et al. Eq. (7), including independence of the
verifying direction.
-/

namespace GeoLean.Statistics.CircularUniformCRPS

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

open GeoLean.Statistics.CircularCRPS (angularDistance score integrable_angularDistance)

local instance circularPeriodPositive : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Uniform probability law on the radian circle. -/
def uniform : Measure CircularCRPS.Circle := AddCircle.haarAddCircle

instance uniform_isAddHaarMeasure : IsAddHaarMeasure uniform := by
  unfold uniform
  infer_instance

instance uniform_isProbabilityMeasure : IsProbabilityMeasure uniform := by
  unfold uniform
  infer_instance

/-- The unnormalized circular volume integral of distance to zero is `π²`. -/
theorem integral_norm_eq_pi_sq : (∫ z : CircularCRPS.Circle, ‖z‖) = Real.pi ^ 2 := by
  rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi)
    (fun z : CircularCRPS.Circle => ‖z‖)]
  have hperiod : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [hperiod]
  have hnorm : (∫ x in -Real.pi..Real.pi, ‖(x : CircularCRPS.Circle)‖) =
      ∫ x in -Real.pi..Real.pi, |x| := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hx
    exact (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) (by positivity)).2
      (by simpa [abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] using
        (abs_le.2 ⟨hx.1, hx.2⟩))
  rw [hnorm]
  have hneg : (∫ x in -Real.pi..0, |x|) = ∫ x in -Real.pi..0, -x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hx
    exact abs_of_nonpos hx.2
  have hpos : (∫ x in 0..Real.pi, |x|) = ∫ x in 0..Real.pi, x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hx
    exact abs_of_nonneg hx.1
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (f := fun x : ℝ => |x|) (a := -Real.pi) (b := 0) (c := Real.pi)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), hneg, hpos]
  rw [intervalIntegral.integral_neg, integral_id, integral_id]
  ring

/-- Normalized mean angular distance from the uniform law to zero. -/
theorem integral_norm_uniform : (∫ z : CircularCRPS.Circle, ‖z‖ ∂uniform) = Real.pi / 2 := by
  have hmeasure : uniform = (ENNReal.ofReal (2 * Real.pi))⁻¹ •
      (volume : Measure CircularCRPS.Circle) := by
    rw [uniform, AddCircle.volume_eq_smul_haarAddCircle, smul_smul,
      ENNReal.inv_mul_cancel (a := ENNReal.ofReal (2 * Real.pi))
        (by simp [Real.pi_pos])
        ENNReal.ofReal_ne_top, one_smul]
  rw [hmeasure, integral_smul_measure, integral_norm_eq_pi_sq,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  field_simp [Real.pi_ne_zero]

/-- Rotation invariance gives the same mean distance to every observation. -/
theorem uniform_observation_expectation (θ : CircularCRPS.Circle) :
    (∫ x, angularDistance (x, θ) ∂uniform) = Real.pi / 2 := by
  have h := integral_add_right_eq_self (μ := uniform)
    (fun z : CircularCRPS.Circle => ‖z‖) (-θ)
  rw [integral_norm_uniform] at h
  simpa [angularDistance, dist_eq_norm, sub_eq_add_neg] using h

/-- The independent-pair angular expectation for the uniform law is `π/2`. -/
theorem uniform_pairExpectation :
    EnergyScore.pairExpectation angularDistance uniform uniform = Real.pi / 2 := by
  rw [EnergyScore.pairExpectation,
    integral_prod_symm _ (integrable_angularDistance uniform uniform)]
  simp_rw [uniform_observation_expectation]
  rw [integral_const, measureReal_univ_eq_one, one_smul]

/-- Grimit et al.'s exact uniform circular score, `π/4`, for every direction. -/
theorem score_uniform (θ : CircularCRPS.Circle) : score uniform θ = Real.pi / 4 := by
  rw [score, uniform_observation_expectation, uniform_pairExpectation]
  ring

end

end GeoLean.Statistics.CircularUniformCRPS

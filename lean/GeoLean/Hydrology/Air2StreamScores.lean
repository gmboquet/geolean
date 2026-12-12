import GeoLean.Statistics.FiniteRMSE
import GeoLean.Statistics.ForecastEfficiency
import Mathlib.Tactic

/-!
# Finite paired score algebra for the air2stream evaluation protocol

Each index denotes one already paired daily simulated/observed temperature.
The definitions reuse the shared finite RMSE and forecast-efficiency modules.
No raw series, two-thirds split, published table entry, calibration skill, or
observational validation is asserted here.
-/

namespace GeoLean.Hydrology.Air2StreamScores

open GeoLean.Statistics

noncomputable section

set_option linter.unusedVariables false

variable {Index : Type*} [Fintype Index]

/-- Root mean square error on an explicitly paired finite record. -/
def pairedRmse (simulation observation : Index → ℝ) : ℝ :=
  FiniteRMSE.rms (fun i => simulation i - observation i)

/-- Nash--Sutcliffe efficiency on the same paired finite record. -/
def pairedNse (simulation observation : Index → ℝ) : ℝ :=
  ForecastEfficiency.nse simulation observation

theorem pairedRmse_eq_sqrt_mse (simulation observation : Index → ℝ) :
    pairedRmse simulation observation =
      Real.sqrt (ForecastEfficiency.mse simulation observation) :=
  (FiniteRMSE.rmse_eq_rms simulation observation).symm

theorem pairedRmse_nonneg (simulation observation : Index → ℝ) :
    0 ≤ pairedRmse simulation observation := Real.sqrt_nonneg _

theorem pairedRmse_self (observation : Index → ℝ) :
    pairedRmse observation observation = 0 := by
  simp [pairedRmse, FiniteRMSE.rms]

/-- A finite simulation perturbation changes RMSE by at most its own RMS.
This is deterministic triangle algebra, with no stochastic independence or
observation-error premise. -/
theorem pairedRmse_perturbation_le
    (simulation observation perturbation : Index → ℝ) :
    pairedRmse (fun i => simulation i + perturbation i) observation ≤
      pairedRmse simulation observation + FiniteRMSE.rms perturbation := by
  simpa only [pairedRmse, add_sub_right_comm] using
    (FiniteRMSE.rms_add_le (fun i => simulation i - observation i) perturbation)

theorem pairedNse_self (observation : Index → ℝ)
    (hvariance : ForecastEfficiency.variance observation ≠ 0) :
    pairedNse observation observation = 1 := by
  simp [pairedNse, ForecastEfficiency.nse, ForecastEfficiency.mse]

/-- The observed-mean benchmark has zero NSE whenever its denominator is
defined, exactly as in the shared finite paired-score module. -/
theorem pairedNse_mean_benchmark [Nonempty Index] (observation : Index → ℝ)
    (hvariance : ForecastEfficiency.variance observation ≠ 0) :
    pairedNse (fun _ => ForecastEfficiency.mean observation) observation = 0 :=
  ForecastEfficiency.mean_flow_nse observation hvariance

#print axioms pairedRmse
#print axioms pairedNse
#print axioms pairedRmse_eq_sqrt_mse
#print axioms pairedRmse_nonneg
#print axioms pairedRmse_self
#print axioms pairedRmse_perturbation_le
#print axioms pairedNse_self
#print axioms pairedNse_mean_benchmark

end

end GeoLean.Hydrology.Air2StreamScores

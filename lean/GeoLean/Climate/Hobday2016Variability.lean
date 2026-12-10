import GeoLean.Climate.Hobday2016Metrics
import GeoLean.Statistics.FiniteVariability

/-!
# Marine heatwave variability conventions

Hobday et al. (2016), Table 2 names the temperature series in its
standard deviation. The dated Python implementation takes the
population deviation of climatological anomalies. The archived
RmarineHeatWaves release takes their sample deviation.
-/

namespace GeoLean.Climate.Hobday2016Variability

open GeoLean.Climate.Hobday2016Metrics
open GeoLean.Statistics.ForecastEfficiency GeoLean.Statistics.FiniteVariability
open scoped BigOperators

variable {Day : Type*} [Fintype Day]

theorem anomaly_variability_eq_temperature_iff (sst climatology : Day → ℝ) :
    standardDeviation (anomaly sst climatology) = standardDeviation sst ↔
      variance climatology = 2 * covariance sst climatology := by
  have ha : 0 ≤ variance (anomaly sst climatology) := variance_nonnegative _
  have ht : 0 ≤ variance sst := variance_nonnegative _
  have hv := variance_sub sst climatology
  change variance (anomaly sst climatology) = _ at hv
  unfold standardDeviation
  constructor
  · intro h
    have hs : variance (anomaly sst climatology) = variance sst := by
      rw [← Real.sq_sqrt ha, ← Real.sq_sqrt ht, h]
    linarith
  · intro h
    rw [hv, h, add_sub_cancel_right]

theorem archived_r_vs_python_deviation (sst climatology : Day → ℝ)
    (hn : 1 < Fintype.card Day) :
    sampleStandardDeviation (anomaly sst climatology) =
      Real.sqrt ((Fintype.card Day : ℝ) / ((Fintype.card Day : ℝ) - 1)) *
        standardDeviation (anomaly sst climatology) :=
  sample_deviation_eq_scale_mul_population _ hn

/-- A flat temperature record can have a nonzero anomaly deviation if
its climatological reference varies over the event. -/
theorem constant_sst_variable_reference_counterexample :
    standardDeviation (fun _ : Fin 2 => (24 : ℝ)) = 0 ∧
      standardDeviation (anomaly (fun _ : Fin 2 => 24)
        (fun day : Fin 2 => if day = 0 then 20 else 22)) = 1 := by
  have ha : anomaly (fun _ : Fin 2 => (24 : ℝ))
      (fun day : Fin 2 => if day = 0 then 20 else 22) =
        (fun day : Fin 2 => if day = 0 then 4 else 2) := by
    funext day
    by_cases h : day = 0 <;> norm_num [anomaly, h]
  constructor
  · simp [standardDeviation, variance_constant]
  · rw [ha]
    norm_num [standardDeviation, variance, mean, Fintype.expect_eq_sum_div_card,
      Fin.sum_univ_two]

#print axioms anomaly_variability_eq_temperature_iff
#print axioms archived_r_vs_python_deviation
#print axioms constant_sst_variable_reference_counterexample

end GeoLean.Climate.Hobday2016Variability

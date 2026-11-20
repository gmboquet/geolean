import GeoLean.Statistics.BernoulliReport

namespace GeoLean.ReportCoverageFixture

open MeasureTheory
open GeoLean.Procedure GeoLean.Statistics.BernoulliReport

private noncomputable def theta : Bernoulli.Parameter := ⟨1/4, by constructor <;> norm_num⟩

private def exactTrace : Trace 1 1 0 where
  candidate := Bernoulli.sample 1 1
  error := fun _ _ => 0
  fallback := fun _ _ => false
  valid := by simp

private def misses (data : Fin 1 → Bool) : Prop :=
  ¬ (intervalLower exactTrace 0 (1/4) data ≤ theta.val * 1 ∧
    theta.val * 1 ≤ intervalUpper exactTrace 1 (1/4) data)

private theorem misses_iff (data : Fin 1 → Bool) : misses data ↔ data 0 = true := by
  cases bit : data 0 <;>
    norm_num [misses, theta, intervalLower, intervalUpper, lower, upper, exactTrace,
      Fin.sum_univ_one, Bernoulli.sample, Bernoulli.output, bit]

theorem failure_probability : (Bernoulli.law 1 theta).real {data | misses data} = 1/4 := by
  let select : (Fin 1 → Bool) → Bool := fun data => data 0
  have event : {data | misses data} = select ⁻¹' {true} := by
    ext data
    exact misses_iff data
  have preserving := measurePreserving_eval (fun _ : Fin 1 => Bernoulli.marginal theta) 0
  have mapped : (Bernoulli.law 1 theta).map select = Bernoulli.marginal theta :=
    preserving.map_eq
  rw [event, measureReal_def, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton true),
    mapped, Bernoulli.marginal_true, ENNReal.toReal_ofReal (by norm_num [theta])]
  rfl

private def parameters : Parameters := ⟨1, 0, 1, 0, 1/4⟩
private def rareReport : Report := ⟨true, [⟨0, ⟨1, true, 1, 0, false, 1, 1⟩⟩], 3/4, 5/4⟩

/-- A valid realized report can miss the mean under its exact sampling law. -/
theorem checked_report_can_miss_mean :
    check 1 parameters rareReport = true ∧ (Bernoulli.law 1 theta).real {data | misses data} ≤ 1/4 ∧
      intervalLower exactTrace 0 (1/4) (fun _ => true) = (rareReport.lower : ℝ) ∧
      intervalUpper exactTrace 1 (1/4) (fun _ => true) = (rareReport.upper : ℝ) ∧
      ¬ (rareReport.lower ≤ (1/4 : ℚ) ∧ (1/4 : ℚ) ≤ rareReport.upper) := by
  refine ⟨by decide +kernel, failure_probability.le, ?_, ?_, by decide +kernel⟩
  · norm_num [intervalLower, lower, exactTrace, Fin.sum_univ_one, Bernoulli.sample, Bernoulli.output, rareReport]
  · norm_num [intervalUpper, upper, exactTrace, Fin.sum_univ_one, Bernoulli.sample, Bernoulli.output, rareReport]

#print axioms failure_probability
#print axioms checked_report_can_miss_mean

end GeoLean.ReportCoverageFixture

import GeoLean.Statistics.CompleteExecution
import GeoLean.Statistics.UniformUnit

/-! A continuous parameter family with a retained interruption and a realized miss. -/
namespace GeoLean.Statistics.ContinuousCompleteExecution

open GeoLean.Statistics.CompleteExecution
open GeoLean.Statistics.JointCalibration (Event Law)
open MeasureTheory Set
open scoped unitInterval

noncomputable def translated (parameter draw : I) : ℝ := (parameter : ℝ) + (draw : ℝ)

theorem translated_measurable (parameter : I) : Measurable (translated parameter) :=
  measurable_const.add measurable_subtype_coe

noncomputable def law (parameter : I) : Law ℝ :=
  ⟨UniformUnit.law.map (translated parameter), Measure.isProbabilityMeasure_map (translated_measurable parameter).aemeasurable⟩

noncomputable def ideal (observation : ℝ) : RealizedReport :=
  ⟨observation - 3 / 4, observation, by linarith⟩

noncomputable def fallback (observation : ℝ) : RealizedReport :=
  ⟨observation - 1, observation + 1, by linarith⟩

def completed : Event ℝ := ⟨Ici (1 / 4), measurableSet_Ici⟩

noncomputable def interpretation (selected : Declaration) : Interpretation I ℝ selected where
  originals := selected.originals
  exact_scope := rfl
  parameter_nonempty := inferInstance
  law := law
  target := fun parameter => ⟨(parameter : ℝ)⟩
  idealReport := fun _ observation => ideal observation
  chanceMeasurable := by
    intro parameter
    exact (measurableSet_le (measurable_id.sub measurable_const) measurable_const).inter
      (measurableSet_le measurable_const measurable_id)
  completed := fun _ => completed

theorem sample_good_mass (selected : Declaration) (parameter : I) :
    (law parameter).measure.real ((interpretation selected).sampling parameter).good = 3 / 4 := by
  let event := (interpretation selected).sampling parameter
  have preimage : translated parameter ⁻¹' event.good = {draw : I | (draw : ℝ) ≤ 3 / 4} := by
    ext draw
    change ((parameter : ℝ) + (draw : ℝ) - 3 / 4 ≤ (parameter : ℝ) ∧
      (parameter : ℝ) ≤ (parameter : ℝ) + (draw : ℝ)) ↔ (draw : ℝ) ≤ 3 / 4
    constructor
    · rintro ⟨below, _⟩
      linarith
    · intro below
      have nonnegative := draw.property.1
      constructor <;> linarith
  change ((UniformUnit.law.map (translated parameter)) event.good).toReal = _
  rw [Measure.map_apply (translated_measurable parameter) event.measurable, preimage]
  exact UniformUnit.threshold_mass (3 / 4) (by norm_num) (by norm_num)

theorem sample_failure_mass (selected : Declaration) (parameter : I) :
    (law parameter).measure.real ((interpretation selected).sampling parameter).bad = 1 / 4 := by
  letI := (law parameter).isProbability
  have partition := measureReal_add_measureReal_compl (μ := (law parameter).measure)
    ((interpretation selected).sampling parameter).measurable
  rw [measureReal_univ_eq_one, sample_good_mass] at partition
  exact (show (law parameter).measure.real ((interpretation selected).sampling parameter).goodᶜ = 1 / 4 by
    linarith)

theorem interruption_mass_bound (parameter : I) :
    (law parameter).measure.real completed.bad ≤ 1 / 4 := by
  have included : translated parameter ⁻¹' completed.bad ⊆ {draw : I | (draw : ℝ) ≤ 1 / 4} := by
    intro draw early
    change ¬ ((1 / 4 : ℝ) ≤ (parameter : ℝ) + (draw : ℝ)) at early
    change (draw : ℝ) ≤ 1 / 4
    linarith [parameter.property.1]
  change ((UniformUnit.law.map (translated parameter)) completed.goodᶜ).toReal ≤ _
  rw [Measure.map_apply (translated_measurable parameter) completed.measurable.compl]
  exact (measureReal_mono included).trans_eq (UniformUnit.threshold_mass (1 / 4) (by norm_num) (by norm_num))

private theorem quarter_le_cast {upper : ℚ} (bound : 1 / 4 ≤ upper) : (1 / 4 : ℝ) ≤ (upper : ℝ) := by
  have castBound : ((1 / 4 : ℚ) : ℝ) ≤ (upper : ℝ) := by exact_mod_cast bound
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using castBound

theorem evidence (selected : Declaration) (sampling : (1 / 4 : ℚ) ≤ selected.samplingRisk)
    (interruption : (1 / 4 : ℚ) ≤ selected.executionRisk) : RiskEvidence (interpretation selected) where
  sampling := fun parameter => ⟨(sample_failure_mass selected parameter).le.trans (quarter_le_cast sampling)⟩
  execution := fun parameter => ⟨(interruption_mass_bound parameter).trans (quarter_le_cast interruption)⟩

noncomputable def exactExecution (selected : Declaration) (parameter : I) :
    Execution (interpretation selected) parameter where
  outcome := fun observation => .reported (ideal observation)
  enclose := fun _ _ _ enclosed => enclosed

noncomputable def fallbackExecution (selected : Declaration) (parameter : I) :
    Execution (interpretation selected) parameter where
  outcome := fun observation => if observation < 1 / 4 then .conservativeFallback (fallback observation)
    else .reported (ideal observation)
  enclose := by
    intro observation _ value enclosed
    have inside : observation - 3 / 4 ≤ value ∧ value ≤ observation := enclosed
    by_cases early : observation < 1 / 4
    · rw [if_pos early]
      change observation - 1 ≤ value ∧ value ≤ observation + 1
      constructor <;> linarith [inside.1, inside.2]
    · rw [if_neg early]
      exact enclosed

noncomputable def interruptedExecution (selected : Declaration) (parameter : I) :
    Execution (interpretation selected) parameter where
  outcome := fun observation => if observation < 1 / 4 then .failed .interrupted
    else .reported (ideal observation)
  enclose := by
    intro observation done _ enclosed
    have notEarly : ¬ observation < 1 / 4 := not_lt.mpr done
    rw [if_neg notEarly]
    exact enclosed

theorem exact_execution_misses_with_positive_mass (selected : Declaration) (parameter : I) :
    (law parameter).measure.real {observation | ¬
      ((exactExecution selected parameter).outcome observation).contains (parameter : ℝ)} = 1 / 4 :=
  sample_failure_mass selected parameter

theorem observation_can_miss (parameter : I) :
    ¬ (ideal (translated parameter ⟨7 / 8, by norm_num⟩)).contains (parameter : ℝ) := by
  rintro ⟨below, _⟩
  change (parameter : ℝ) + 7 / 8 - 3 / 4 ≤ (parameter : ℝ) at below
  linarith

#print axioms sample_good_mass
#print axioms sample_failure_mass
#print axioms interruption_mass_bound
#print axioms evidence
#print axioms exact_execution_misses_with_positive_mass
#print axioms observation_can_miss

end GeoLean.Statistics.ContinuousCompleteExecution

import GeoLean.FEM.RefinedQoICoverage
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.MeasurableSpace.Instances

namespace GeoLean.RefinedQoICoverageFixture
open GeoLean.FEM.RefinedQoICoverage
open GeoLean.Statistics MeasureTheory ProbabilityTheory JointCalibration
open scoped BigOperators ENNReal

private def original : Selection :=
  ⟨⟨"original-scientific-model", 23⟩, ⟨"original-discharge-qoi", 29⟩,
    [⟨"coarse-mesh", 31⟩, ⟨"medium-mesh", 37⟩, ⟨"fine-mesh", 41⟩],
    ⟨"two-outcome-law", 43⟩, ⟨"registered-observation-procedure", 47⟩,
    ⟨[1 / 4, 1 / 8], 1 / 8, 1 / 8, 1 / 8⟩⟩

theorem original_three_mesh_selection_admitted :
    (CheckedSelection.check original original).isSome = true := by
  decide +kernel

private def checked : CheckedSelection original original :=
  (CheckedSelection.check original original).get original_three_mesh_selection_admitted

private noncomputable def trace : Trace Bool original where
  target := fun _ => 5 / 2
  mesh := fun _ index =>
    if index.val = 0 then 2 else if index.val = 1 then 9 / 4 else 19 / 8
  solver := fun _ => 15 / 8
  reported := fun world => if world then 0 else 7 / 4

theorem exact_refined_and_total_radii :
    original.radii.numerical = 5 / 8 ∧ original.radii.total = 3 / 4 := by
  decide +kernel

private theorem numerical (world : Bool) : trace.NumericalAt world := by
  refine ⟨?_, ?_, ?_⟩
  · intro index bounded
    have within : index < 2 := bounded
    interval_cases index <;> norm_num [Trace.level, trace, original, ErrorRadii.step]
  · norm_num [Trace.level, trace, original]
  · norm_num [Trace.level, trace, original]

private theorem statistical_false : trace.StatisticalAt false := by
  norm_num [Trace.StatisticalAt, trace, original]

theorem reported_worlds_remain_distinguishable :
    trace.CoveredAt false ∧ ¬ trace.CoveredAt true := by
  refine ⟨trace.covered_of_layered false (numerical false) statistical_false, ?_⟩
  unfold Trace.CoveredAt
  rw [exact_refined_and_total_radii.2]
  norm_num [trace]

private noncomputable def law : Law Bool where
  measure := (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  isProbability := ⟨by
    simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩

private def numericEvent : Event Bool := ⟨Set.univ, MeasurableSet.univ⟩
private def statisticalEvent : Event Bool := ⟨{false}, measurableSet_singleton false⟩

private theorem failed_statistical_event_has_half_mass :
    law.measure.real statisticalEvent.bad = 1 / 2 := by
  have bad : statisticalEvent.bad = {true} := by
    ext world
    cases world <;> simp [statisticalEvent, Event.bad]
  rw [bad]
  have half : law.measure {true} = (1 / 2 : ℝ≥0∞) := by
    simp [law, Measure.add_apply, Measure.smul_apply, Set.indicator]
  rw [measureReal_def, half]
  norm_num [ENNReal.toReal_div]

private noncomputable def evidence : CoverageEvidence trace where
  lawSource := original.law
  lawSource_exact := rfl
  law := law
  numerical := numericEvent
  statistical := statisticalEvent
  numericalRisk := 0
  statisticalRisk := 1 / 2
  numerical_sound := fun world _ => numerical world
  statistical_sound := by
    intro world present
    have eq : world = false := present
    subst world
    exact statistical_false
  numerical_budget := ⟨by simp only [numericEvent, Event.bad, Set.compl_univ, measureReal_empty, le_refl]⟩
  statistical_budget := ⟨failed_statistical_event_has_half_mass.le⟩

theorem original_scoped_refinement_report_has_half_coverage :
    (1 / 2 : ℝ) ≤ law.measure.real
      (trace.coverageEvent (measurable_of_countable _) (measurable_of_countable _)).good := by
  have computed := (checked.same_law_coverage trace evidence
    (measurable_of_countable _) (measurable_of_countable _)).2
  norm_num [evidence] at computed
  exact computed

theorem reordered_original_meshes_refused :
    (CheckedSelection.check original {original with meshLevels := original.meshLevels.reverse}).isNone = true := by
  decide +kernel

theorem foreign_quantity_refused :
    (CheckedSelection.check original {original with quantity := ⟨"foreign-volume-qoi", 29⟩}).isNone = true := by
  decide +kernel

theorem foreign_law_refused :
    (CheckedSelection.check original {original with law := ⟨"foreign-law", 43⟩}).isNone = true := by
  decide +kernel

theorem foreign_procedure_refused :
    (CheckedSelection.check original {original with procedure := ⟨"foreign-observation-procedure", 47⟩}).isNone =
      true := by
  decide +kernel

theorem missing_second_refinement_contribution_refused :
    let amended := {original with radii := {original.radii with adjacent := [1 / 4]}}
    (CheckedSelection.check amended amended).isNone = true := by
  decide +kernel

private def omittedSolver : Selection := {original with radii := {original.radii with solver := 0}}

private noncomputable def traceWithoutSolver : Trace Bool omittedSolver where
  target := trace.target
  mesh := trace.mesh
  solver := trace.solver
  reported := trace.reported

theorem exact_coarse_solver_difference_prevents_zero_allowance :
    ¬ traceWithoutSolver.NumericalAt false := by
  intro falseWitness
  have bound := falseWitness.2.2
  norm_num [Trace.level, traceWithoutSolver, omittedSolver, trace, original] at bound

theorem same_law_refuses_zero_statistical_failure_risk :
    ¬ Risk.Bound law.measure statisticalEvent.bad 0 := by
  intro falseBudget
  have bound := falseBudget.bound
  rw [failed_statistical_event_has_half_mass] at bound
  norm_num at bound

#print axioms original_three_mesh_selection_admitted
#print axioms exact_refined_and_total_radii
#print axioms reported_worlds_remain_distinguishable
#print axioms original_scoped_refinement_report_has_half_coverage
#print axioms reordered_original_meshes_refused
#print axioms foreign_quantity_refused
#print axioms foreign_law_refused
#print axioms foreign_procedure_refused
#print axioms missing_second_refinement_contribution_refused
#print axioms exact_coarse_solver_difference_prevents_zero_allowance
#print axioms same_law_refuses_zero_statistical_failure_risk

end GeoLean.RefinedQoICoverageFixture

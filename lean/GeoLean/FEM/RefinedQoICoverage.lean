import GeoLean.FEM.RefinementConvergence
import GeoLean.General.ScientificTypes
import GeoLean.Statistics.JointCalibration

namespace GeoLean.FEM.RefinedQoICoverage
open GeoLean.General
open GeoLean.Statistics MeasureTheory JointCalibration
open scoped BigOperators

structure ErrorRadii where
  adjacent : List ℚ
  terminal : ℚ
  solver : ℚ
  statistical : ℚ
  deriving DecidableEq

structure Selection where
  scientificContext : SourceIndex
  quantity : SourceIndex
  meshLevels : List SourceIndex
  law : SourceIndex
  procedure : SourceIndex
  radii : ErrorRadii
  deriving DecidableEq

def Selection.Valid (selected : Selection) : Prop :=
  selected.meshLevels.length = selected.radii.adjacent.length + 1 ∧
  (∀ radius ∈ selected.radii.adjacent, 0 ≤ radius) ∧
    0 ≤ selected.radii.terminal ∧ 0 ≤ selected.radii.solver ∧ 0 ≤ selected.radii.statistical

instance (selected : Selection) : Decidable selected.Valid := by
  unfold Selection.Valid
  infer_instance

def ErrorRadii.step (radii : ErrorRadii) (index : Nat) : ℚ :=
  radii.adjacent[index]?.getD 0

def ErrorRadii.numerical (radii : ErrorRadii) : ℚ :=
  radii.terminal + (∑ i ∈ Finset.range radii.adjacent.length, radii.step i) + radii.solver

def ErrorRadii.total (radii : ErrorRadii) : ℚ :=
  radii.numerical + radii.statistical

structure CheckedSelection (selected submitted : Selection) : Type where
  original : submitted = selected
  valid : selected.Valid

def CheckedSelection.check (selected submitted : Selection) : Option (CheckedSelection selected submitted) :=
  if exact : submitted = selected ∧ selected.Valid then some ⟨exact.1, exact.2⟩ else none

theorem CheckedSelection.check_accepts {selected submitted} :
    (check selected submitted).isSome = true ↔ submitted = selected ∧ selected.Valid := by
  unfold check
  split <;> simp_all

theorem CheckedSelection.mesh_has_every_step {selected submitted} (checked : CheckedSelection selected submitted)
    {index : Nat} (step : index < selected.radii.adjacent.length) :
    index < selected.meshLevels.length ∧ index + 1 < selected.meshLevels.length := by
  rw [checked.valid.1]
  omega

/-- Every discrete value is indexed by one position of the selected original mesh roster. -/
structure Trace (Ω : Type*) (selected : Selection) where
  target : Ω → ℝ
  mesh : Ω → Fin selected.meshLevels.length → ℝ
  solver : Ω → ℝ
  reported : Ω → ℝ

def Trace.level {Ω : Type*} {selected : Selection} (trace : Trace Ω selected) (world : Ω) (index : Nat) : ℝ :=
  if recorded : index < selected.meshLevels.length then trace.mesh world ⟨index, recorded⟩ else 0

def Trace.NumericalAt {Ω : Type*} {selected : Selection} (trace : Trace Ω selected) (world : Ω) : Prop :=
  (∀ index < selected.radii.adjacent.length,
    |trace.level world (index + 1) - trace.level world index| ≤ (selected.radii.step index : ℝ)) ∧
  |trace.target world - trace.level world selected.radii.adjacent.length| ≤ (selected.radii.terminal : ℝ) ∧
  |trace.level world 0 - trace.solver world| ≤ (selected.radii.solver : ℝ)

def Trace.StatisticalAt {Ω : Type*} {selected : Selection} (trace : Trace Ω selected) (world : Ω) : Prop :=
  |trace.solver world - trace.reported world| ≤ (selected.radii.statistical : ℝ)

def Trace.CoveredAt {Ω : Type*} {selected : Selection} (trace : Trace Ω selected) (world : Ω) : Prop :=
  |trace.target world - trace.reported world| ≤ (selected.radii.total : ℝ)

theorem Trace.numerical_enclosure {Ω : Type*} {selected : Selection} (trace : Trace Ω selected) (world : Ω)
    (numerical : trace.NumericalAt world) :
    |trace.target world - trace.solver world| ≤ (selected.radii.numerical : ℝ) := by
  obtain ⟨refinement, tail, algebraic⟩ := numerical
  have result := RefinementConvergence.finite_qoi_solver_enclosure (trace.level world)
    (fun index => (selected.radii.step index : ℝ)) selected.radii.adjacent.length
    (trace.target world) (trace.solver world) (selected.radii.terminal : ℝ) (selected.radii.solver : ℝ)
    refinement tail algebraic
  simpa only [ErrorRadii.numerical, Rat.cast_add, Rat.cast_sum] using result

theorem Trace.covered_of_layered {Ω : Type*} {selected : Selection} (trace : Trace Ω selected) (world : Ω)
    (numerical : trace.NumericalAt world) (statistical : trace.StatisticalAt world) :
    trace.CoveredAt world := by
  rw [CoveredAt, ErrorRadii.total, Rat.cast_add]
  exact (abs_sub_le _ (trace.solver world) _).trans (add_le_add (trace.numerical_enclosure world numerical) statistical)

def Trace.coverageEvent {Ω : Type*} [MeasurableSpace Ω] {selected : Selection} (trace : Trace Ω selected)
    (targetMeasurable : Measurable trace.target) (reportMeasurable : Measurable trace.reported) : Event Ω where
  good := {world | trace.CoveredAt world}
  measurable := measurableSet_le (targetMeasurable.sub reportMeasurable).abs measurable_const

structure CoverageEvidence {Ω : Type*} [MeasurableSpace Ω] {selected : Selection} (trace : Trace Ω selected) where
  lawSource : SourceIndex
  lawSource_exact : lawSource = selected.law
  law : Law Ω
  numerical : Event Ω
  statistical : Event Ω
  numericalRisk : ℝ
  statisticalRisk : ℝ
  numerical_sound : ∀ world ∈ numerical.good, trace.NumericalAt world
  statistical_sound : ∀ world ∈ statistical.good, trace.StatisticalAt world
  numerical_budget : Risk.Bound law.measure numerical.bad numericalRisk
  statistical_budget : Risk.Bound law.measure statistical.bad statisticalRisk

/-- Compose marginal failure budgets on one selected probability law without an independence premise. -/
theorem CheckedSelection.same_law_coverage {Ω : Type*} [MeasurableSpace Ω] {selected submitted : Selection}
    (_checked : CheckedSelection selected submitted) (trace : Trace Ω selected)
    (evidence : CoverageEvidence trace) (targetMeasurable : Measurable trace.target)
    (reportMeasurable : Measurable trace.reported) :
    evidence.lawSource = selected.law ∧
      1 - evidence.numericalRisk - evidence.statisticalRisk ≤
        evidence.law.measure.real (trace.coverageEvent targetMeasurable reportMeasurable).good := by
  letI := evidence.law.isProbability
  refine ⟨evidence.lawSource_exact, (joint_coverage evidence.law evidence.numerical evidence.statistical
    evidence.numericalRisk evidence.statisticalRisk evidence.numerical_budget evidence.statistical_budget).trans ?_⟩
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro world both
  exact trace.covered_of_layered world (evidence.numerical_sound world both.1)
    (evidence.statistical_sound world both.2)

#print axioms CheckedSelection.check_accepts
#print axioms CheckedSelection.mesh_has_every_step
#print axioms Trace.numerical_enclosure
#print axioms Trace.covered_of_layered
#print axioms CheckedSelection.same_law_coverage

end GeoLean.FEM.RefinedQoICoverage

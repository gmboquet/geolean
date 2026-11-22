import GeoLean.Statistics.DependentRiskSource
import GeoLean.Statistics.JointRisk
import Mathlib.Data.Rat.BigOperators
import Mathlib.Probability.Process.Stopping

/-! Candidate-selected original risk channels and registered calibration branches. -/
namespace GeoLean.Statistics.JointRiskProfile

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.JointCalibration (Event Law)
open MeasureTheory ProbabilityTheory
open scoped BigOperators

structure Scope where
  candidate : SourceIndex
  law : SourceIndex
  procedure : SourceIndex
  selector : SourceIndex
  deriving DecidableEq

abbrev Direct := DependentRiskSource.Marginal

structure Calibration where
  branch : SourceIndex
  eventFamily : SourceIndex
  filtration : SourceIndex
  stopRule : SourceIndex
  warrant : SourceIndex
  risk : ℚ
  deriving DecidableEq

structure Declaration where
  originals : Scope
  numerical : Direct
  sampling : Direct
  execution : Direct
  selection : Direct
  calibration : List Calibration
  maximumRisk : ℚ
  deriving DecidableEq

abbrev Index (selected : Declaration) := Fin selected.calibration.length

def Declaration.branch (selected : Declaration) (index : Index selected) : Calibration :=
  selected.calibration[index]

def Declaration.channelRisk (selected : Declaration) : JointRisk.Channel → ℚ
  | .numerical => selected.numerical.risk
  | .sampling => selected.sampling.risk
  | .execution => selected.execution.risk
  | .selection => selected.selection.risk
  | .calibration => min 1 (∑ index : Index selected, (selected.branch index).risk)

def Declaration.totalRisk (selected : Declaration) : ℚ :=
  min 1 (∑ channel, selected.channelRisk channel)

def Declaration.Valid (selected : Declaration) : Prop :=
  selected.calibration ≠ [] ∧ (selected.calibration.map Calibration.branch).Nodup ∧
    (∀ row ∈ [selected.numerical, selected.sampling, selected.execution, selected.selection],
      0 ≤ row.risk ∧ row.risk ≤ 1) ∧
    (∀ row ∈ selected.calibration, 0 ≤ row.risk ∧ row.risk ≤ 1) ∧
    selected.totalRisk ≤ selected.maximumRisk ∧ selected.maximumRisk ≤ 1

instance (selected : Declaration) : Decidable selected.Valid := by
  unfold Declaration.Valid
  infer_instance

def Declaration.budget (selected : Declaration) : JointRisk.Budget (Index selected) where
  numerical := selected.numerical.risk
  sampling := selected.sampling.risk
  execution := selected.execution.risk
  selection := selected.selection.risk
  calibration := fun index => (selected.branch index).risk

theorem Declaration.exact_charge (selected : Declaration) (channel : JointRisk.Channel) :
    (selected.channelRisk channel : ℝ) = selected.budget.risk channel := by
  cases channel <;> simp only [Declaration.channelRisk, Declaration.budget, JointRisk.Budget.risk,
    Rat.cast_min, Rat.cast_one, Rat.cast_sum]

theorem Declaration.exact_total (selected : Declaration) :
    (selected.totalRisk : ℝ) = min 1 selected.budget.total := by
  simp only [Declaration.totalRisk, JointRisk.Budget.total, Rat.cast_min, Rat.cast_one,
    Rat.cast_sum, Declaration.exact_charge]

structure DirectMeaning {Ω : Type*} [MeasurableSpace Ω] (law : Law Ω) (selected : Direct) where
  original : Direct
  exact_scope : original = selected
  success : Event Ω
  evidence : Risk.Bound law.measure success.bad (selected.risk : ℝ)

structure CalibrationMeaning {Ω : Type*} [MeasurableSpace Ω] (law : Law Ω) (selected : Calibration) where
  original : Calibration
  exact_scope : original = selected
  family : ℕ → Event Ω
  filtration : Filtration ℕ ‹MeasurableSpace Ω›
  time : Ω → ℕ
  legal_stop : IsStoppingTime filtration time
  evidence : Risk.Bound law.measure {ω | ∃ n, ω ∈ (family n).bad} (selected.risk : ℝ)

structure SelectionMeaning {Ω : Type*} [MeasurableSpace Ω] (law : Law Ω) (selected : Declaration) where
  original : Direct
  exact_scope : original = selected.selection
  choose : Ω → Option (Index selected)
  fibers : ∀ index, MeasurableSet {ω | choose ω = index}
  evidence : Risk.Bound law.measure {ω | choose ω = none} (selected.selection.risk : ℝ)

structure Interpretation (Ω : Type*) [MeasurableSpace Ω] (selected : Declaration) where
  originals : Scope
  exact_scope : originals = selected.originals
  law : Law Ω
  numerical : DirectMeaning law selected.numerical
  sampling : DirectMeaning law selected.sampling
  execution : DirectMeaning law selected.execution
  calibration : ∀ index : Index selected, CalibrationMeaning law (selected.branch index)
  selection : SelectionMeaning law selected

def Interpretation.plan {Ω : Type*} [MeasurableSpace Ω] {selected : Declaration}
    (meaning : Interpretation Ω selected) : JointRisk.Plan Ω (Index selected) where
  numerical := meaning.numerical.success
  sampling := meaning.sampling.success
  execution := meaning.execution.success
  family := fun index => (meaning.calibration index).family
  time := fun index => (meaning.calibration index).time
  timeFibers := fun index time =>
    (meaning.calibration index).filtration.le time _
      ((meaning.calibration index).legal_stop.measurableSet_eq_of_countable time)
  choose := meaning.selection.choose
  choiceFibers := meaning.selection.fibers

theorem Interpretation.joint_evidence {Ω : Type*} [MeasurableSpace Ω] {selected : Declaration}
    (meaning : Interpretation Ω selected) : JointRisk.Evidence meaning.law meaning.plan selected.budget :=
  ⟨meaning.numerical.evidence, meaning.sampling.evidence, meaning.execution.evidence,
    fun index => (meaning.calibration index).evidence, meaning.selection.evidence⟩

theorem Interpretation.conditional_coverage {Ω : Type*} [MeasurableSpace Ω] {selected : Declaration}
    (meaning : Interpretation Ω selected) :
    meaning.law.measure.real meaning.plan.successᶜ ≤ (selected.totalRisk : ℝ) ∧
      1 - (selected.totalRisk : ℝ) ≤ meaning.law.measure.real meaning.plan.success := by
  rw [selected.exact_total]
  exact ⟨(JointRisk.failure_budget meaning.joint_evidence).bound, JointRisk.coverage meaning.joint_evidence⟩

theorem Interpretation.declined_is_failure {Ω : Type*} [MeasurableSpace Ω] {selected : Declaration}
    (meaning : Interpretation Ω selected) {ω : Ω} (declined : meaning.selection.choose ω = none) :
    ω ∈ meaning.plan.successᶜ :=
  meaning.plan.refused_outside_success declined

#print axioms Declaration.exact_charge
#print axioms Declaration.exact_total
#print axioms Interpretation.joint_evidence
#print axioms Interpretation.conditional_coverage
#print axioms Interpretation.declined_is_failure

end GeoLean.Statistics.JointRiskProfile

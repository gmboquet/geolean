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

#print axioms Declaration.exact_charge
#print axioms Declaration.exact_total

end GeoLean.Statistics.JointRiskProfile

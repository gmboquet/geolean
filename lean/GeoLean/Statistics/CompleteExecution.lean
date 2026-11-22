import GeoLean.General.ScientificTypes
import GeoLean.Statistics.JointCalibration
import GeoLean.Statistics.ProcedureCoverage

/-! Parameter-indexed coverage with complete, data-dependent executions. -/
namespace GeoLean.Statistics

def RealizedReport.contains (report : RealizedReport) (target : ℝ) : Prop :=
  report.lower ≤ target ∧ target ≤ report.upper

namespace CompleteExecution

open GeoLean.General (SourceIndex)
open GeoLean.Scientific.Measures (Ty Value)
open GeoLean.Statistics.JointCalibration (Event Law)
open MeasureTheory

structure Scope where
  parameterSpace : SourceIndex
  lawFamily : SourceIndex
  target : SourceIndex
  procedure : SourceIndex
  executionEnvelope : SourceIndex
  deriving DecidableEq

structure Declaration where
  originals : Scope
  outputType : Ty
  samplingRisk : ℚ
  executionRisk : ℚ
  deriving DecidableEq

def Declaration.Valid (selected : Declaration) : Prop :=
  selected.outputType.Valid ∧ 0 ≤ selected.samplingRisk ∧ 0 ≤ selected.executionRisk ∧
    selected.samplingRisk + selected.executionRisk ≤ 1

instance (selected : Declaration) : Decidable selected.Valid := by
  unfold Declaration.Valid
  infer_instance

inductive FailureReason where
  | numerical
  | interrupted
  | exhausted
  deriving DecidableEq, Repr

inductive Outcome where
  | reported (report : RealizedReport)
  | conservativeFallback (report : RealizedReport)
  | failed (reason : FailureReason)

def Outcome.contains (outcome : Outcome) (target : ℝ) : Prop :=
  match outcome with
  | .reported report | .conservativeFallback report => report.contains target
  | .failed _ => False

structure Interpretation (Parameter Ω : Type*) [MeasurableSpace Ω] (selected : Declaration) where
  originals : Scope
  exact_scope : originals = selected.originals
  parameter_nonempty : Nonempty Parameter
  law : Parameter → Law Ω
  target : Parameter → Value selected.outputType ℝ
  idealReport : Parameter → Ω → RealizedReport
  chanceMeasurable : ∀ parameter,
    MeasurableSet {ω | (idealReport parameter ω).contains (target parameter).value}
  completed : Parameter → Event Ω

def Interpretation.sampling {Parameter Ω : Type*} [MeasurableSpace Ω] {selected : Declaration}
    (meaning : Interpretation Parameter Ω selected) (parameter : Parameter) : Event Ω where
  good := {ω | (meaning.idealReport parameter ω).contains (meaning.target parameter).value}
  measurable := meaning.chanceMeasurable parameter

/-- Every attempted observation has an outcome. Outside the common execution
envelope, ordinary and fallback reports both contain the ideal interval. -/
structure Execution {Parameter Ω : Type*} [MeasurableSpace Ω] {selected : Declaration}
    (meaning : Interpretation Parameter Ω selected) (parameter : Parameter) where
  outcome : Ω → Outcome
  enclose : ∀ ω, ω ∈ (meaning.completed parameter).good → ∀ value,
    (meaning.idealReport parameter ω).contains value → (outcome ω).contains value

theorem Execution.failed_in_envelope {Parameter Ω : Type*} [MeasurableSpace Ω] {selected : Declaration}
    {meaning : Interpretation Parameter Ω selected} {parameter : Parameter}
    (execution : Execution meaning parameter) {ω : Ω} {reason : FailureReason}
    (failed : execution.outcome ω = .failed reason) : ω ∈ (meaning.completed parameter).bad := by
  intro completed
  let ideal := meaning.idealReport parameter ω
  have member := execution.enclose ω completed ideal.lower ⟨le_rfl, ideal.ordered⟩
  rw [failed] at member
  exact member

theorem Execution.success_on_common_event {Parameter Ω : Type*} [MeasurableSpace Ω] {selected : Declaration}
    {meaning : Interpretation Parameter Ω selected} {parameter : Parameter}
    (execution : Execution meaning parameter) {ω : Ω}
    (good : ω ∈ (meaning.sampling parameter).good ∩ (meaning.completed parameter).good) :
    (execution.outcome ω).contains (meaning.target parameter).value :=
  execution.enclose ω good.2 (meaning.target parameter).value good.1

#print axioms Execution.failed_in_envelope
#print axioms Execution.success_on_common_event

end CompleteExecution
end GeoLean.Statistics

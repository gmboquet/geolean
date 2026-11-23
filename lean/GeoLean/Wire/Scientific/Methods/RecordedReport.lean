import GeoLean.Statistics.BernoulliReport
import GeoLean.Wire.Scientific.Methods.ExactLinearSolution

namespace GeoLean.Scientific.Methods

open GeoLean.Wire GeoLean.Scientific.Objects GeoLean.Scientific.Predicates
open GeoLean.Statistics.BernoulliReport

def reportParameters {entries reference} (procedure : ProcedureView entries reference) : Parameters where
  count := procedure.experiment.object.payload.value.count.val
  lower := procedure.experiment.model.object.payload.value.outputRange.lower.value
  upper := procedure.experiment.model.object.payload.value.outputRange.upper.value
  numerical := procedure.object.payload.value.numerical.value
  radius := procedure.object.payload.value.radius.value

structure RecordedReportCertificate {entries reference} (unique : Graph.UniqueEntries entries)
    (procedure : ProcedureView entries reference) (report : Report) where
  solution : ExactSolution unique procedure.experiment.model
  checked : Conditions (solution.value (modelCoordinate procedure.experiment.model))
    (reportParameters procedure) report

/-- Check the recorded arithmetic against the actual model and procedure.
The linear solve proposes a rational coefficient whose source equations
are checked before it is used to validate any entry or support bound. -/
def certifyRecordedReport {entries reference} (unique : Graph.UniqueEntries entries)
    (procedure : ProcedureView entries reference) (report : Report) :
    Option (RecordedReportCertificate unique procedure report) := do
  let model := procedure.experiment.model
  let solution ← certifyExactSolution unique model
  if checked : Conditions (solution.value (modelCoordinate model)) (reportParameters procedure) report then
    some ⟨solution, checked⟩
  else none

theorem RecordedReportCertificate.support {entries reference} (unique : Graph.UniqueEntries entries)
    (procedure : ProcedureView entries reference) (report : Report)
    (certificate : RecordedReportCertificate unique procedure report)
    (stable : MatrixStability procedure.experiment.model.matrix) (bit : Bool) :
    ((reportParameters procedure).lower : ℝ) ≤
      GeoLean.Bernoulli.output (modelCoefficient unique procedure.experiment.model stable) bit ∧
    GeoLean.Bernoulli.output (modelCoefficient unique procedure.experiment.model stable) bit ≤
      ((reportParameters procedure).upper : ℝ) := by
  rw [certificate.solution.coefficient unique procedure.experiment.model stable]
  exact checked_support certificate.checked bit

/-- A report checked against the resolved model retains the total procedure's
interval on all recorded draws, including the full-support failures. -/
theorem RecordedReportCertificate.observed_interval {entries reference} (unique : Graph.UniqueEntries entries)
    (procedure : ProcedureView entries reference) (report : Report)
    (certificate : RecordedReportCertificate unique procedure report)
    (stable : MatrixStability procedure.experiment.model.matrix) :
    let parameters := reportParameters procedure
    ∃ coefficient : ℚ,
      modelCoefficient unique procedure.experiment.model stable = (coefficient : ℝ) ∧
      ∃ checked : Conditions coefficient parameters report,
        let count := checked_count checked
        let trace := GeoLean.RecordedRun.trace (blocks report.draws) count (coefficient : ℝ)
          parameters.lower parameters.upper parameters.numerical (checked_entries checked)
        let input := GeoLean.RecordedRun.observed (blocks report.draws) count
        GeoLean.Procedure.intervalLower trace parameters.lower parameters.radius input = (report.lower : ℝ) ∧
          GeoLean.Procedure.intervalUpper trace parameters.upper parameters.radius input = (report.upper : ℝ) := by
  exact ⟨_, certificate.solution.coefficient unique procedure.experiment.model stable,
    certificate.checked, checked_interval certificate.checked⟩

#print axioms RecordedReportCertificate.observed_interval

end GeoLean.Scientific.Methods

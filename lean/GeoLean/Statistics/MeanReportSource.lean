import GeoLean.Statistics.MeanReport
import GeoLean.Statistics.UniformBoxSource

namespace GeoLean.Statistics.MeanReportSource
open GeoLean.Wire GeoLean.Wire.Fields

def claim? (bits : Nat) (value : Value) : Option MeanReport.Claim := do
  let f ← object? ["format","procedure","inputs","values","execution_error","center","radius"] value
  literal? "scicert-mean-report-claim/0.1" (← field? f "format")
  let procedure ← UniformBoxSource.claim? bits (← field? f "procedure")
  let inputs ← array? (array? (rational? bits)) (← field? f "inputs")
  let values ← array? (rational? bits) (← field? f "values")
  if inputs.length ≤ 128 ∧ values.length ≤ 128 ∧ (inputs.all (fun row => row.length ≤ 16)) then
    some ⟨procedure,inputs,values,← rational? bits (← field? f "execution_error"),
      ← rational? bits (← field? f "center"),← rational? bits (← field? f "radius")⟩
  else none

theorem claim_source_fields {bits original report} (accepted : claim? bits original = some report) :
    ∃ fields,
      object? ["format","procedure","inputs","values","execution_error","center","radius"] original = some fields ∧
      (field? fields "format").bind (literal? "scicert-mean-report-claim/0.1") = some () ∧
      (field? fields "procedure").bind (UniformBoxSource.claim? bits) = some report.procedure ∧
      (field? fields "inputs").bind (array? (array? (rational? bits))) = some report.inputs ∧
      (field? fields "values").bind (array? (rational? bits)) = some report.values ∧
      (field? fields "execution_error").bind (rational? bits) = some report.executionError ∧
      (field? fields "center").bind (rational? bits) = some report.center ∧
      (field? fields "radius").bind (rational? bits) = some report.radius ∧
      report.inputs.length ≤ 128 ∧ report.values.length ≤ 128 ∧
      (report.inputs.all (fun row => row.length ≤ 16)) = true := by
  simp [claim?, Option.bind_eq_some_iff] at accepted
  obtain ⟨fields, originalFields, format, formatField, exactFormat, procedureOriginal, procedureField,
    procedure, exactProcedure, inputsOriginal, inputsField, inputs, exactInputs,
    valuesOriginal, valuesField, values, exactValues, accepted⟩ := accepted
  obtain ⟨bounded, errorOriginal, errorField, executionError, exactError, centerOriginal, centerField, center,
    exactCenter, radiusOriginal, radiusField, radius, exactRadius, rfl⟩ := accepted
  obtain ⟨marker, exactFormat⟩ := exactFormat
  cases marker
  exact ⟨fields, originalFields,
    Option.bind_eq_some_iff.mpr ⟨format, formatField, exactFormat⟩,
    Option.bind_eq_some_iff.mpr ⟨procedureOriginal, procedureField, exactProcedure⟩,
    Option.bind_eq_some_iff.mpr ⟨inputsOriginal, inputsField, exactInputs⟩,
    Option.bind_eq_some_iff.mpr ⟨valuesOriginal, valuesField, exactValues⟩,
    Option.bind_eq_some_iff.mpr ⟨errorOriginal, errorField, exactError⟩,
    Option.bind_eq_some_iff.mpr ⟨centerOriginal, centerField, exactCenter⟩,
    Option.bind_eq_some_iff.mpr ⟨radiusOriginal, radiusField, exactRadius⟩,
    bounded.1, bounded.2.1, List.all_eq_true.mpr fun row member => decide_eq_true (bounded.2.2 row member)⟩

private def observedArithmetic? (bits : Nat) (original : Value) :
    Option {report : MeanReport.Claim // MeanReport.Valid report} := do
  let report ← claim? bits original
  if valid : MeanReport.Valid report then some ⟨report, valid⟩ else none

/-- Replay the arithmetic for the original recorded observations. -/
def replayObservedArithmetic (bits : Nat) (bytes : List UInt8) (limits : Limits) :
    Option {report : MeanReport.Claim // MeanReport.Valid report} :=
  decodeBytes (observedArithmetic? bits) bytes limits

theorem replayObservedArithmetic_sound {bits bytes limits result}
    (accepted : replayObservedArithmetic bits bytes limits = some result) :
    (∃ original, Grammar.ByteDocument bytes original ∧ Grammar.Admissible limits bytes original ∧
      claim? bits original = some result.val) ∧
      MeanReport.ObservedRule result.val ∧
      MeanReport.average (fun i => (MeanReport.recordedOutput result.val i).value) = (result.val.center : ℝ) := by
  obtain ⟨original, document, admitted, checked⟩ := decodeBytes_sound accepted
  refine ⟨⟨original, document, admitted, ?_⟩,
    MeanReport.observed_rule result.val result.property, MeanReport.recorded_center result.val result.property⟩
  unfold observedArithmetic? at checked
  obtain ⟨report, parsed, valid⟩ := Option.bind_eq_some_iff.mp checked
  split at valid
  · cases valid
    exact parsed
  · contradiction

#print axioms claim_source_fields
#print axioms replayObservedArithmetic_sound
end GeoLean.Statistics.MeanReportSource

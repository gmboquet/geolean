import GeoLean.Wire.Scientific.Methods.EnclosureMeanRules
import GeoLean.Wire.Scientific.Methods.RecordedReport

namespace GeoLean.SourceBernoulliEnclosureFixture

open GeoLean.Wire GeoLean.Scientific.Objects GeoLean.Scientific.Predicates
open GeoLean.Scientific.Methods GeoLean.Statistics.BernoulliReport GeoLean.RecordedRun

set_option maxRecDepth 50000
set_option maxHeartbeats 40000000

private structure SelectedProcedure where
  packet : Graph.Packet
  unique : Graph.UniqueEntries packet.objects
  reference : TypedRef "procedure"
  procedure : ProcedureView packet.objects reference

private def select (raw : String) : Option SelectedProcedure := do
  let packet ← (Graph.decodePacketBytes raw.toUTF8.data.toList {bytes := 4096}).toOption
  let .isTrue unique := inferInstanceAs (Decidable (Graph.UniqueEntries packet.objects)) | none
  let [root] := packet.roots | none
  let reference ← decodeTypedRef "procedure" (Graph.refValue root)
  let procedure ← resolveProcedure packet.objects reference
  return ⟨packet, unique, reference, procedure⟩

private def enclosure (raw : String) (error : ℚ := 1/4) :
    Option (ℚ × ℚ × (ℚ × ℚ) × (ℚ × ℚ) × Bool) := do
  let source ← select raw
  let model := source.procedure.experiment.model
  let candidate := procedureCandidate source.procedure
  let stable ← certifyMatrix model.matrix
  let numeric ← certifyNumerical source.unique model candidate stable error
  let pointwise : PointwiseData source.packet.objects :=
    ⟨source.procedure.experiment.object.payload.value.model, ⟨model, stable⟩, candidate, numeric.error⟩
  let support ← certifyEnclosureSupport source.unique pointwise
  let usedExactSolve := match support.coefficientRange with
    | .band .. => false
    | .exactSolution _ => true
  return (stable.lower, residualSquare source.unique model candidate,
    pointwiseBounds source.unique pointwise false, pointwiseBounds source.unique pointwise true, usedExactSolve)

private def reported (raw : String) (report : Report) : Option (ℚ × ℚ × ℚ) := do
  let source ← select raw
  let certified ← certifyRecordedReport source.unique source.procedure report
  let coordinate := modelCoordinate source.procedure.experiment.model
  return (certified.solution.value coordinate, report.lower, report.upper)

private def clipped := include_str "../../fixtures/pointwise_bernoulli/clipped.json"
private def wide := include_str "../../fixtures/pointwise_bernoulli/wide.json"
private def excludesZero := include_str "../../fixtures/pointwise_bernoulli/excludes-zero.json"
private def excludesOne := include_str "../../fixtures/pointwise_bernoulli/excludes-one.json"

private def fallback (bit : Bool) (lower upper : ℚ) : Entry :=
  ⟨cond bit 1 0, bit, 0, 0, true, lower, upper⟩

private def verified : Entry :=
  ⟨1, true, 3/8, 1/4, false, 1/8, 1/2⟩

private def report (first second : Entry) (lower upper : ℚ) : Report :=
  ⟨true, [⟨0, first⟩, ⟨1, second⟩], lower, upper⟩

private def mixed := report (fallback false 0 (1/2)) verified (-7/16) 1
private def fullFallback := report (fallback false 0 (1/2)) (fallback true 0 (1/2)) (-1/2) 1
private def shortFallback := report (fallback false 0 0) (fallback true 0 (1/2)) (-1/2) (3/4)
private def noZero := report (fallback false (1/8) (1/2)) (fallback true (1/8) (1/2)) (-3/8) 1
private def noOne := report (fallback false 0 (1/4)) (fallback true 0 (1/4)) (-1/2) (3/4)

theorem clipped_bounds :
    enclosure clipped = some (2, 5/32, (0, 0), (1/8, 1/2), true) := by decide +kernel

theorem wide_bounds :
    enclosure wide = some (2, 5/32, (0, 0), (1/8, 5/8), false) := by decide +kernel

theorem understated_radius_refused : (enclosure clipped (1/8)).isNone = true := by decide +kernel

theorem excluded_supports_resolve :
    (select excludesZero).isSome = true ∧ (select excludesOne).isSome = true := by decide +kernel

theorem pointwise_excludes_zero_refused : (enclosure excludesZero).isNone = true := by decide +kernel

theorem pointwise_excludes_one_refused : (enclosure excludesOne).isNone = true := by decide +kernel

theorem mixed_report_interval : reported clipped mixed = some (1/2, -7/16, 1) := by decide +kernel

theorem full_fallback_report_interval :
    reported clipped fullFallback = some (1/2, -1/2, 1) := by decide +kernel

theorem narrowed_fallback_refused : (reported clipped shortFallback).isNone = true := by decide +kernel

theorem report_excludes_zero_refused : (reported excludesZero noZero).isNone = true := by decide +kernel

theorem report_excludes_one_refused : (reported excludesOne noOne).isNone = true := by decide +kernel

theorem unsealed_report_refused :
    (reported clipped {mixed with sealed := false}).isNone = true := by decide +kernel

#print axioms clipped_bounds
#print axioms wide_bounds
#print axioms understated_radius_refused
#print axioms excluded_supports_resolve
#print axioms pointwise_excludes_zero_refused
#print axioms pointwise_excludes_one_refused
#print axioms mixed_report_interval
#print axioms full_fallback_report_interval
#print axioms narrowed_fallback_refused
#print axioms report_excludes_zero_refused
#print axioms report_excludes_one_refused
#print axioms unsealed_report_refused

end GeoLean.SourceBernoulliEnclosureFixture

import GeoLean.OneStrata.R03.PriorContradiction

/-! Verify the producer summary embedded in a OneStrata R03 ablation report
against the exact trajectory reconstructed from the selected originals. -/
namespace GeoLean.OneStrata.R03.SectionSummary

open GeoLean.Wire
open GeoLean.Proof.OneStrataUseSource (CheckedSection Interval Request Trajectory)
open GeoLean.Proof.OneStrataRegisteredChart (literalAt)
open PriorContradiction (Originals CheckedInputs CheckedEnvelope EnvelopeFields ablationLimits)

structure Summary where
  positions : Nat
  rawReversals : Nat
  suppliedWindows : Nat
  windowMisses : List Nat
  adjustedRange : Interval
  deriving DecidableEq

private def publishedAge? : Value → Option ℚ
  | .string text => GeoLean.Proof.OneStrataDecimal.decimalText? text
  | _ => none

private def publishedRange? : Value → Option Interval
  | .array [lower, upper] => do return ⟨← publishedAge? lower, ← publishedAge? upper⟩
  | _ => none

private def boundedCount? := Fields.natural? 4096

def published? (target : Request) (requestPin : String) (envelope : EnvelopeFields) :
    Option Summary := do
  let report ← envelope.1.lookup "section"
  let fields ← Fields.object? ["format", "profile_id", "release_id", "time_axis", "source_kind",
    "section_sha256", "metadata_sha256", "request_sha256", "position_count", "status", "issues",
    "raw_age_reversals", "valid_input_windows", "adjusted_estimates_outside_input_window",
    "adjusted_range_ma", "fresh_inference_established", "empirical_accuracy_established",
    "interval_coverage_established", "checkpoint_authenticated", "rsi_eligibility_established"] report
  literalAt fields "format" "scicert-onestrata-section-check/1"
  literalAt fields "profile_id" target.profile
  literalAt fields "release_id" target.release
  literalAt fields "time_axis" target.timeAxis
  literalAt fields "source_kind" "retained-precomputed-section"
  literalAt fields "section_sha256" target.sectionDigest
  literalAt fields "metadata_sha256" target.metadataDigest
  literalAt fields "request_sha256" requestPin
  literalAt fields "status" "TRAJECTORY_CHECKS_PASSED"
  let .array [] ← fields.lookup "issues" | none
  guard (["fresh_inference_established", "empirical_accuracy_established", "interval_coverage_established",
    "checkpoint_authenticated", "rsi_eligibility_established"].all fun field =>
      match fields.lookup field with | some (.bool false) => true | _ => false)
  return ⟨← fields.lookup "position_count" >>= boundedCount?,
    ← fields.lookup "raw_age_reversals" >>= boundedCount?,
    ← fields.lookup "valid_input_windows" >>= boundedCount?,
    ← fields.lookup "adjusted_estimates_outside_input_window" >>= Fields.array? boundedCount?,
    ← fields.lookup "adjusted_range_ma" >>= publishedRange?⟩

def summarize (trajectory : Trajectory) : Summary :=
  ⟨trajectory.positions, trajectory.rawReversals.length, trajectory.validWindows,
    trajectory.windowMisses, trajectory.adjustedRange⟩

structure Checked {hash selected request sectionRaw service limits}
    {producer : CheckedSection hash selected request sectionRaw service limits} {original : Originals}
    {inputs : CheckedInputs producer original} (_envelope : CheckedEnvelope inputs) where
  published : Summary
  reportRead : Fields.decodeBytes (fun value =>
    inputs.envelope? value >>= published? producer.target selected) original.report ablationLimits = some published
  correspondence : summarize inputs.trajectory = published

def check {hash selected request sectionRaw service limits}
    {producer : CheckedSection hash selected request sectionRaw service limits} {original : Originals}
    {inputs : CheckedInputs producer original} (envelope : CheckedEnvelope inputs) : Option (Checked envelope) := do
  let ⟨summary, reportRead⟩ ← envelope.select (published? producer.target selected)
  if correspondence : summarize inputs.trajectory = summary then
    some ⟨summary, reportRead, correspondence⟩
  else none

end GeoLean.OneStrata.R03.SectionSummary

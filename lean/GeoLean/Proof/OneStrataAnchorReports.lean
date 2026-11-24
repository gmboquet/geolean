import GeoLean.Proof.OneStrataAnchorOriginals

/-! Match the complete original anchor reports to the independently replayed
row values. Agreement carries the scoped scoring decision and leaves the
scientific and field authority flags false. -/
namespace GeoLean.Proof.OneStrataAnchorReports

open GeoLean.Wire
open ControlledStudyOriginals (Hasher Pinned)
open OneStrataUseSource (Interval Position)
open OneStrataRegisteredChart (Object ContactSide literalAt)
open OneStrataAnchorOriginals (Admission Originals CheckedAnchors Comparison criteria?)
open OneStrataAnchorScore (ToleranceDecision IntervalRelationship)

private def checkEq [DecidableEq α] (read : Option α) (expected : α) : Option Unit :=
  guard (read = some expected)

private def bool? : Value → Option Bool
  | .bool flag => some flag
  | _ => none

private def decimalText? : Value → Option ℚ
  | .string text => do
    let .number value ← OneStrataDecimal.decodeBytes text.toUTF8.data.toList ⟨256, 1, 1, 256⟩ | none
    return value
  | _ => none

private def band? (number? : Value → Option ℚ) : Value → Option Interval
  | .array [lower, upper] => do return ⟨← number? lower, ← number? upper⟩
  | _ => none

private def sideName : ContactSide → String
  | .unique => "unique"
  | .shallower => "shallower"
  | .deeper => "deeper"

private def decisionName : ToleranceDecision → String
  | .within => "WITHIN_TOLERANCE"
  | .outside => "OUTSIDE_TOLERANCE"
  | .unresolved => "UNRESOLVED"

private def relationshipName : IntervalRelationship → String
  | .disjoint => "DISJOINT"
  | .overlaps => "OVERLAP"
  | .encloses => "CONTAINS"

def Comparison.adverse (row : Comparison) : Bool :=
  row.result.rawDecision == .outside || row.result.adjustedDecision == .outside || !row.result.withinWidth

def status (rows : List Comparison) : String :=
  if rows.any Comparison.adverse then "REJECTED" else "OPEN"

theorem status_rejected_iff (rows : List Comparison) :
    status rows = "REJECTED" ↔ ∃ row ∈ rows, Comparison.adverse row = true := by
  unfold status
  cases isAdverse : rows.any Comparison.adverse <;> simp [isAdverse, ← List.any_eq_true]

private def number? := Fields.rational? 4096

private def checkAges (value : Value) (position : Position) (readNumber : Value → Option ℚ) : Option Unit := do
  let fields ← Fields.object? ["raw_age", "adjusted_age", "reported_interval"] value
  checkEq (fields.lookup "raw_age" >>= readNumber) position.rawAge
  checkEq (fields.lookup "adjusted_age" >>= readNumber) position.adjustedAge
  checkEq (fields.lookup "reported_interval" >>= band? readNumber) position.reportedInterval

private def checkPoint (value : Value) (error : Interval) (decision : ToleranceDecision) : Option Unit := do
  let fields ← Fields.object? ["absolute_error_band_bp_years", "decision"] value
  checkEq (fields.lookup "absolute_error_band_bp_years" >>= band? number?) error
  literalAt fields "decision" (decisionName decision)

private def checkScore (fields : Object) (row : Comparison) : Option Unit := do
  checkEq (fields.lookup "criteria" >>= criteria?) row.criteria
  checkPoint (← fields.lookup "raw") row.result.rawError row.result.rawDecision
  checkPoint (← fields.lookup "adjusted") row.result.adjustedError row.result.adjustedDecision
  let reported ← fields.lookup "reported_interval" >>= Fields.object?
    ["width_bp_years", "relationship_to_observed", "width_within_limit"]
  checkEq (reported.lookup "width_bp_years" >>= number?) row.result.reportedWidth
  literalAt reported "relationship_to_observed" (relationshipName row.result.relationship)
  checkEq (reported.lookup "width_within_limit" >>= bool?) row.result.withinWidth

private def checkRow (row : Comparison) (value : Value) (scored : Bool) : Option Unit := do
  let originalKeys := ["position", "producer_marker", "producer_height", "depth_m", "side", "producer", "dated_control"]
  let scoreKeys := if scored then ["criteria", "raw", "adjusted", "reported_interval"] else []
  let fields ← Fields.object? (originalKeys ++ scoreKeys) value
  checkEq (fields.lookup "position" >>= Fields.natural? 65536) row.original.index
  literalAt fields "producer_marker" row.original.label
  checkEq (fields.lookup "producer_height" >>= decimalText?) row.original.height
  checkEq (fields.lookup "depth_m" >>= number?) row.depth
  literalAt fields "side" (sideName row.side)
  let producer ← fields.lookup "producer" >>= Fields.object? ["reported_ma", "registered_bp_years"]
  checkAges (← producer.lookup "reported_ma") row.original decimalText?
  checkAges (← producer.lookup "registered_bp_years") row.calendar number?
  let control ← fields.lookup "dated_control" >>= Fields.object?
    ["source", "role", "family", "calibration_group", "observed_bp_years"]
  literalAt control "source" row.controlDigest
  literalAt control "role" "withheld"
  literalAt control "family" row.family
  literalAt control "calibration_group" row.calibrationGroup
  checkEq (control.lookup "observed_bp_years" >>= band? number?) row.observed
  if scored then checkScore fields row else some ()

private def scienceFlags := ["physical_correspondence_established", "independent_observation_established",
  "producer_training_exclusion_established", "empirical_accuracy_established", "interval_coverage_established"]

private def chartMatches (limits : Limits) (fields : Object) (key : String) (expected : Value) : Option Unit := do
  let actual ← fields.lookup key
  let actualBytes ← (Canonical.canonicalEncode actual limits).toOption
  let expectedBytes ← (Canonical.canonicalEncode expected limits).toOption
  guard (actualBytes == expectedBytes)

def matchesReport {hash permit originals} (checked : CheckedAnchors hash permit originals)
    (raw : List UInt8) (limits : Limits) (scored : Bool) : Option Unit := do
  guard (raw.length ≤ 1048576)
  let keys := ["format", "status", "registration_sha256", "section_sha256", "metadata_sha256",
    "section_request_sha256", "profile_id", "release_id", "chronology_sha256", "time_registration",
    "depth_registration", "anchors"] ++ scienceFlags
  let scoredKeys := if scored then ["request_sha256", "registration_report_sha256", "calibration_sha256",
    "field_qualification_established"] else []
  let fields ← Fields.decodeBytes (Fields.object? (keys ++ scoredKeys)) raw limits
  if scored then
    literalAt fields "format" "scicert-onestrata-anchor-comparison-result/1"
    literalAt fields "status" (status checked.comparisons)
    literalAt fields "request_sha256" permit.comparisonDigest
    literalAt fields "registration_report_sha256" permit.registrationReportDigest
    literalAt fields "calibration_sha256" checked.context.calibrationDigest
    checkEq (fields.lookup "field_qualification_established" >>= bool?) false
  else
    literalAt fields "format" "scicert-onestrata-registered-anchors-result/1"
    literalAt fields "status" "OPEN"
  literalAt fields "registration_sha256" permit.registrationDigest
  literalAt fields "section_sha256" permit.sectionDigest
  literalAt fields "metadata_sha256" permit.metadataDigest
  literalAt fields "section_request_sha256" permit.requestDigest
  literalAt fields "profile_id" checked.context.profile
  literalAt fields "release_id" checked.context.releaseId
  literalAt fields "chronology_sha256" checked.context.chronologyDigest
  chartMatches limits fields "time_registration" checked.context.timeRegistration
  chartMatches limits fields "depth_registration" checked.context.depthRegistration
  scienceFlags.forM fun key => checkEq (fields.lookup key >>= bool?) false
  let anchors ← fields.lookup "anchors" >>= Fields.object? (checked.comparisons.map Comparison.control)
  checked.comparisons.forM fun row => do
    checkRow row (← anchors.lookup row.control) scored

structure CheckedReports {hash : Hasher} {permit : Admission} {originals : Originals}
    (anchors : CheckedAnchors hash permit originals) (raw : List UInt8) (pin : String) (limits : Limits) : Type where
  comparisonPinned : Pinned hash raw pin
  registrationMatches : matchesReport anchors originals.registrationReport limits false = some ()
  comparisonMatches : matchesReport anchors raw limits true = some ()

def bindOriginals {hash : Hasher} {permit : Admission} {originals : Originals}
    (anchors : CheckedAnchors hash permit originals) (raw : List UInt8) (pin : String) (limits : Limits) :
    Option (CheckedReports anchors raw pin limits) := do
  guard (!permit.restrictedDigests.contains pin && !(originals.proofRoots permit).any (·.2 == pin))
  let .isTrue comparisonPinned := inferInstanceAs (Decidable (Pinned hash raw pin)) | none
  let .isTrue registrationMatches := inferInstanceAs (Decidable
    (matchesReport anchors originals.registrationReport limits false = some ())) | none
  let .isTrue comparisonMatches := inferInstanceAs (Decidable (matchesReport anchors raw limits true = some ())) | none
  return ⟨comparisonPinned, registrationMatches, comparisonMatches⟩

theorem CheckedReports.original_reports {hash permit originals}
    {anchors : CheckedAnchors hash permit originals} {raw pin limits}
    (checked : CheckedReports anchors raw pin limits) :
    Pinned hash originals.registrationReport permit.registrationReportDigest ∧
    Pinned hash raw pin ∧ matchesReport anchors originals.registrationReport limits false = some () ∧
    matchesReport anchors raw limits true = some () :=
  ⟨anchors.original_roots.2.1, checked.comparisonPinned, checked.registrationMatches, checked.comparisonMatches⟩

end GeoLean.Proof.OneStrataAnchorReports

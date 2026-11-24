import GeoLean.Proof.OneStrataRegisteredChart

/-! Reconstruct admitted OneStrata registered-anchor comparisons. The host
authenticates the producer observation, reviewer, custodian, signature
timestamps, current trust and all selected roots. The kernel opens the control
and worksheet roster only after checking correspondence and custody order. -/
namespace GeoLean.Proof.OneStrataAnchorOriginals

open GeoLean.Wire
open GeoLean.General.TemporalTargetSource (identifier?)
open ControlledStudyOriginals (Hasher Pinned)
open OneStrataUseSource (CheckedSection Interval Position)
open OneStrataRegisteredChart
open OneStrataAnchorScore (Criteria Score score)

structure Issuer where
  name : String
  keyDigest : String

structure Admission where
  registrationDigest : String
  registrationReportDigest : String
  comparisonDigest : String
  protocolDigest : String
  releaseDigest : String
  producerProtocol : String
  observerAttestation : String
  requestDigest : String
  sectionDigest : String
  metadataDigest : String
  authorityRoot : String
  producer : Issuer
  observer : Issuer
  reviewer : Issuer
  custodian : Issuer
  protocolAt : Nat
  producerStarted : Nat
  producerAttested : Nat
  releaseAt : Nat
  evaluatedAt : Nat
  exposedFamilies : List String
  exposedDigests : List String
  restrictedDigests : List String

structure Originals where
  registration : List UInt8
  registrationReport : List UInt8
  comparison : List UInt8
  protocol : List UInt8
  release : List UInt8
  chronology : List UInt8

def Originals.proofRoots (originals : Originals) (permit : Admission) : List (List UInt8 × String) :=
  [(originals.registration, permit.registrationDigest), (originals.registrationReport, permit.registrationReportDigest),
    (originals.comparison, permit.comparisonDigest), (originals.protocol, permit.protocolDigest),
    (originals.release, permit.releaseDigest)]

private def requireOriginal (hash : Hasher) (blocked : List String) (pin : String)
    (read : String → Option (List UInt8)) : Option (List UInt8) := do
  guard (!blocked.contains pin)
  let raw ← read pin
  guard (raw.length ≤ 1048576 ∧ Pinned hash raw pin)
  return raw

def criteria? (value : Value) : Option Criteria := do
  let fields ← Fields.object? ["raw_tolerance_bp_years", "adjusted_tolerance_bp_years",
    "maximum_reported_interval_width_bp_years"] value
  let raw ← fields.lookup "raw_tolerance_bp_years" >>= Fields.rational? 4096
  let adjusted ← fields.lookup "adjusted_tolerance_bp_years" >>= Fields.rational? 4096
  let width ← fields.lookup "maximum_reported_interval_width_bp_years" >>= Fields.rational? 4096
  guard (0 ≤ raw ∧ 0 ≤ adjusted ∧ 0 ≤ width)
  return ⟨raw, adjusted, width⟩

private structure Selection where
  family : String
  calibrationGroup : String

private def selection? (value : Value) : Option Selection := do
  let fields ← Fields.object? ["family", "calibration_group"] value
  return ⟨← fields.lookup "family" >>= identifier?, ← fields.lookup "calibration_group" >>= identifier?⟩

private structure ReleaseRow where
  control : String
  worksheet : String
  collectedAt : Nat

private def releaseRow? (value : Value) : Option ReleaseRow := do
  let fields ← Fields.object? ["control_sha256", "worksheet_sha256", "collected_at"] value
  return ⟨← fields.lookup "control_sha256" >>= pin?, ← fields.lookup "worksheet_sha256" >>= pin?,
    ← fields.lookup "collected_at" >>= Fields.natural? (2 ^ 63 - 1)⟩

private def contrast? (events : List String) (value : Value) : Option String := do
  let fields ← Fields.object? ["id", "left", "right"] value
  let left ← fields.lookup "left" >>= identifier?
  let right ← fields.lookup "right" >>= identifier?
  guard (left != right && events.contains left && events.contains right)
  fields.lookup "id" >>= identifier?

private def equalField (limits : Limits) (first second : Object) (key : String) : Bool :=
  match first.lookup key, second.lookup key with
  | some left, some right =>
    match Canonical.canonicalEncode left limits, Canonical.canonicalEncode right limits with
    | .ok leftBytes, .ok rightBytes => leftBytes == rightBytes
    | _, _ => false
  | _, _ => false

private structure AnchorInput where
  anchor : Anchor
  source : ControlRef
  selection : Selection
  releaseRow : ReleaseRow
  criteria : Criteria

structure Context where
  profile : String
  releaseId : String
  chronologyDigest : String
  calibrationDigest : String
  timeRegistration : Value
  depthRegistration : Value

private structure Prepared where
  context : Context
  chart : Chart
  anchors : List AnchorInput
  nonwithheld : List ControlRef
  partition : String
  method : String

private def chartKeys := ["time_registration", "depth_registration", "anchors"]

private def nonwithheldMatches (fields : Object) (source : ControlRef) : Bool :=
  let check := do
    let value ← fields.lookup source.name
    controlRef? (.object (("id", .string source.name) :: (← Fields.object? ["source", "role"] value)))
  check == some source

/-- Reconstruct the prospectively matched roster and release metadata without
receiving any dated original or worksheet from the selected reader. -/
private def prepare (hash : Hasher) (limits : Limits) (permit : Admission) (originals : Originals)
    (profile releaseId : String) : Option Prepared := do
  guard (permit.protocolAt < permit.producerStarted ∧ permit.producerStarted ≤ permit.producerAttested ∧
    permit.producerAttested < permit.releaseAt ∧ permit.releaseAt ≤ permit.evaluatedAt)
  let issuers := [permit.producer, permit.observer, permit.reviewer, permit.custodian]
  let issuerNames := issuers.map Issuer.name
  let issuerKeys := issuers.map Issuer.keyDigest
  let roots := (originals.proofRoots permit).map Prod.snd ++ [permit.producerProtocol, permit.observerAttestation,
    permit.requestDigest, permit.sectionDigest, permit.metadataDigest, permit.authorityRoot]
  guard (issuerNames.Nodup ∧ issuerKeys.Nodup ∧ roots.Nodup)
  guard (issuers.all fun issuer => !issuer.name.isEmpty && Graph.digestSyntax issuer.keyDigest &&
    !permit.restrictedDigests.contains issuer.name && !permit.restrictedDigests.contains issuer.keyDigest)
  guard (roots.all fun pin => Graph.digestSyntax pin && !permit.restrictedDigests.contains pin)
  let comparison ← Fields.decodeBytes (Fields.object? ["format", "registration_sha256", "registration_report_sha256",
    "criteria"]) originals.comparison limits
  literalAt comparison "format" "scicert-onestrata-anchor-comparison-request/1"
  literalAt comparison "registration_sha256" permit.registrationDigest
  literalAt comparison "registration_report_sha256" permit.registrationReportDigest
  let registration ← Fields.decodeBytes (Fields.object? (["format", "section", "metadata", "section_request",
    "chronology"] ++ chartKeys)) originals.registration limits
  literalAt registration "format" "scicert-onestrata-registered-anchors/1"
  literalAt registration "section" permit.sectionDigest
  literalAt registration "metadata" permit.metadataDigest
  literalAt registration "section_request" permit.requestDigest
  let chronologyPin ← registration.lookup "chronology" >>= pin?
  guard (!roots.contains chronologyPin && !permit.restrictedDigests.contains chronologyPin)
  guard (Pinned hash originals.chronology chronologyPin)
  let chronology ← Fields.decodeBytes (Fields.object? ["format", "request_id", "model", "calibration", "controls",
    "events", "contrasts"]) originals.chronology limits
  literalAt chronology "format" "scicert-joint-chronology-request/1"
  let _ ← chronology.lookup "request_id" >>= identifier?
  let timeRegistration ← registration.lookup "time_registration"
  let depthRegistration ← registration.lookup "depth_registration"
  let chart ← chart? timeRegistration depthRegistration
  let anchors ← registration.lookup "anchors" >>= Fields.array? anchor?
  let names := anchors.map Anchor.control
  guard (0 < anchors.length ∧ anchors.length ≤ 64 ∧ names.Nodup ∧ (anchors.map Anchor.position).Nodup)
  let registered ← chronology.lookup "controls" >>= Fields.array? controlRef?
  let controlPins := registered.map ControlRef.source
  guard (registered.length ≤ 64 ∧ (registered.map ControlRef.name).Nodup ∧ controlPins.Nodup)
  guard (registered.any (fun source => source.role == .fit))
  let withheld := registered.filter (·.role == .withheld)
  let nonwithheld := registered.filter (·.role != .withheld)
  guard (List.Perm (withheld.map ControlRef.name) names)
  let model ← chronology.lookup "model" >>= pin?
  let calibration ← chronology.lookup "calibration" >>= pin?
  let events ← chronology.lookup "events" >>= Fields.array? location?
  let eventNames := events.map Location.name
  let eventFamilies := events.map Location.family
  guard (0 < events.length ∧ events.length ≤ 32 ∧ eventNames.Nodup)
  let contrasts ← chronology.lookup "contrasts" >>= Fields.array? (contrast? eventNames)
  guard (0 < contrasts.length ∧ contrasts.length ≤ 32 ∧ contrasts.Nodup)
  let protocol ← Fields.decodeBytes (Fields.object? (["format", "producer_protocol_sha256", "profile_id", "release_id",
    "criteria", "selected_controls", "nonwithheld_controls", "model_sha256", "calibration_sha256", "events",
    "contrasts", "source_partition_sha256", "dating_method_sha256", "domain_reviewer", "measurement_custodian"] ++
    chartKeys)) originals.protocol limits
  literalAt protocol "format" "scicert-onestrata-anchor-protocol/1"
  literalAt protocol "producer_protocol_sha256" permit.producerProtocol
  literalAt protocol "profile_id" profile
  literalAt protocol "release_id" releaseId
  literalAt protocol "model_sha256" model
  literalAt protocol "calibration_sha256" calibration
  literalAt protocol "domain_reviewer" permit.reviewer.name
  literalAt protocol "measurement_custodian" permit.custodian.name
  guard (chartKeys.all (equalField limits registration protocol) &&
    ["events", "contrasts"].all (equalField limits chronology protocol) && equalField limits comparison protocol "criteria")
  let otherSources ← protocol.lookup "nonwithheld_controls" >>= Fields.object? (nonwithheld.map ControlRef.name)
  guard (nonwithheld.all (nonwithheldMatches otherSources))
  let selected ← protocol.lookup "selected_controls" >>= Fields.object? names
  let partition ← protocol.lookup "source_partition_sha256" >>= pin?
  let method ← protocol.lookup "dating_method_sha256" >>= pin?
  let release ← Fields.decodeBytes (Fields.object? ["format", "protocol_sha256", "section_sha256",
    "producer_observer_attestation_sha256", "controls"]) originals.release limits
  literalAt release "format" "scicert-onestrata-anchor-release/1"
  literalAt release "protocol_sha256" permit.protocolDigest
  literalAt release "section_sha256" permit.sectionDigest
  literalAt release "producer_observer_attestation_sha256" permit.observerAttestation
  let released ← release.lookup "controls" >>= Fields.object? names
  let criteria ← comparison.lookup "criteria" >>= Fields.object? names
  let inputs ← anchors.mapM fun anchor => do
    let source ← withheld.find? (·.name == anchor.control)
    let selection ← selected.lookup anchor.control >>= selection?
    let row ← released.lookup anchor.control >>= releaseRow?
    guard (source.source == row.control && row.collectedAt ≤ permit.releaseAt)
    return ⟨anchor, source, selection, row, ← criteria.lookup anchor.control >>= criteria?⟩
  let families := inputs.map (·.selection.family)
  let controls := withheld.map ControlRef.source
  let worksheets := inputs.map (·.releaseRow.worksheet)
  let forecast := roots ++ [chronologyPin, model, calibration, partition, method] ++ nonwithheld.map ControlRef.source
  let blocked := forecast ++ permit.exposedDigests ++ permit.restrictedDigests
  guard (families.Nodup ∧ (families.all fun family => !(permit.exposedFamilies ++ eventFamilies).contains family))
  guard ((controls ++ worksheets).all (fun pin => !blocked.contains pin) &&
    worksheets.all (fun pin => !controls.contains pin))
  return ⟨⟨profile, releaseId, chronologyPin, calibration, timeRegistration, depthRegistration⟩,
    chart, inputs, nonwithheld, partition, method⟩

structure Comparison where
  control : String
  controlDigest : String
  worksheetDigest : String
  family : String
  calibrationGroup : String
  sectionName : String
  sourceDatum : String
  targetDatum : String
  side : ContactSide
  depth : ℚ
  original : Position
  calendar : Position
  observed : Interval
  criteria : Criteria
  result : Score

private def producerRow {hash selected request sectionRaw service limits}
    (checked : CheckedSection hash selected request sectionRaw service limits) (anchor : Anchor) : Option Position := do
  let row ← checked.observed.positions[anchor.position - 1]?
  guard (row.index = anchor.position ∧ row.suppliedWindow.isNone ∧ !row.label.isEmpty)
  let domain := checked.producer.domain
  let interval := row.reportedInterval
  guard (domain.contains row.rawAge && domain.contains interval.lower && domain.contains interval.upper &&
    interval.contains row.adjustedAge)
  return row

private def projection (chart : Chart) (input : AnchorInput) (row : Position)
    (dated : DatedControl) : Option Comparison := do
  let depth := chart.depthAt row.height
  guard (dated.location.name = input.source.name ∧ dated.location.sectionName = chart.sectionName ∧
    dated.location.depth = depth ∧ dated.location.side = input.anchor.side ∧
    dated.location.family = input.selection.family ∧ dated.calibrationGroup = input.selection.calibrationGroup)
  let shifted := chart.calendarPosition row
  return ⟨input.source.name, input.source.source, input.releaseRow.worksheet, dated.location.family,
    dated.calibrationGroup, chart.sectionName, chart.sourceDatum, chart.targetDatum, input.anchor.side, depth,
    row, shifted, dated.observation, input.criteria, score shifted dated.observation input.criteria⟩

structure CheckedAnchors (hash : Hasher) (permit : Admission) (originals : Originals) where
  rootsPinned : ∀ root ∈ originals.proofRoots permit, Pinned hash root.1 root.2
  context : Context
  comparisons : List Comparison

private structure Preflight (hash : Hasher) (permit : Admission) (originals : Originals) where
  rootsPinned : ∀ root ∈ originals.proofRoots permit, Pinned hash root.1 root.2
  context : Context
  chart : Chart
  anchors : List (AnchorInput × Position)

private def preflight {hash selected request sectionRaw service limits}
    (checked : CheckedSection hash selected request sectionRaw service limits)
    (permit : Admission) (originals : Originals) (readForecast : String → Option (List UInt8)) :
    Option (Preflight hash permit originals) := do
  guard (selected = permit.requestDigest ∧ checked.target.sectionDigest = permit.sectionDigest ∧
    checked.target.metadataDigest = permit.metadataDigest)
  let .isTrue rootsPinned := inferInstanceAs (Decidable (∀ root ∈ originals.proofRoots permit,
    root.1.length ≤ 1048576 ∧ Pinned hash root.1 root.2)) | none
  let plan ← prepare hash limits permit originals checked.target.profile checked.target.release
  let rows ← plan.anchors.mapM fun input => producerRow checked input.anchor
  let get := fun pin => requireOriginal hash permit.restrictedDigests pin readForecast
  let _ ← get plan.partition
  let _ ← get plan.method
  let fitted ← plan.nonwithheld.mapM fun source => do
    let dated ← get source.source >>= fun raw => Fields.decodeBytes datedControl? raw limits
    guard (dated.location.name == source.name)
    return dated
  let fitFamilies := fitted.map (·.location.family)
  guard (plan.anchors.all fun input => !fitFamilies.contains input.selection.family)
  return ⟨fun root present => (rootsPinned root present).2, plan.context, plan.chart, plan.anchors.zip rows⟩

/-- Permit the exact withheld originals only after validating original
forecast evidence. The pairs are the dating record and worksheet digests. -/
def allowedDatedOriginals {hash selected request sectionRaw service limits}
    (checked : CheckedSection hash selected request sectionRaw service limits)
    (permit : Admission) (originals : Originals) (readForecast : String → Option (List UInt8)) :
    Option (List (String × String)) := do
  let ready ← preflight checked permit originals readForecast
  return ready.anchors.map fun (input, _) => (input.source.source, input.releaseRow.worksheet)

def compareOriginals {hash selected request sectionRaw service limits}
    (checked : CheckedSection hash selected request sectionRaw service limits)
    (permit : Admission) (originals : Originals)
    (readForecast readDated : String → Option (List UInt8)) :
    Option (CheckedAnchors hash permit originals) := do
  let ready ← preflight checked permit originals readForecast
  let get := fun pin => requireOriginal hash permit.restrictedDigests pin readDated
  let output ← ready.anchors.mapM fun (input, row) => do
    let dated ← get input.source.source >>= fun raw => Fields.decodeBytes datedControl? raw limits
    let _ ← get input.releaseRow.worksheet
    projection ready.chart input row dated
  return ⟨ready.rootsPinned, ready.context, output⟩

theorem compareOriginals_requires_permit {hash selected request sectionRaw service limits}
    (checked : CheckedSection hash selected request sectionRaw service limits)
    (permit : Admission) (originals : Originals) (readForecast readDated : String → Option (List UInt8))
    (refused : allowedDatedOriginals checked permit originals readForecast = none) :
    compareOriginals checked permit originals readForecast readDated = none := by
  unfold allowedDatedOriginals at refused
  cases prepared : preflight checked permit originals readForecast with
  | none => simp [compareOriginals, prepared]
  | some ready => simp [prepared] at refused

theorem CheckedAnchors.original_roots {hash permit originals} (result : CheckedAnchors hash permit originals) :
    Pinned hash originals.registration permit.registrationDigest ∧
    Pinned hash originals.registrationReport permit.registrationReportDigest ∧
    Pinned hash originals.comparison permit.comparisonDigest ∧ Pinned hash originals.protocol permit.protocolDigest ∧
    Pinned hash originals.release permit.releaseDigest := by
  exact ⟨result.rootsPinned (originals.registration, permit.registrationDigest) (by simp [Originals.proofRoots]),
    result.rootsPinned (originals.registrationReport, permit.registrationReportDigest) (by simp [Originals.proofRoots]),
    result.rootsPinned (originals.comparison, permit.comparisonDigest) (by simp [Originals.proofRoots]),
    result.rootsPinned (originals.protocol, permit.protocolDigest) (by simp [Originals.proofRoots]),
    result.rootsPinned (originals.release, permit.releaseDigest) (by simp [Originals.proofRoots])⟩

end GeoLean.Proof.OneStrataAnchorOriginals

import GeoLean.Wire.Graph.ConfirmedRoot
import GeoLean.Proof.OneStrataAnchorReports
import GeoLean.Proof.OneStrataReference
import GeoLean.Language.V1.Parser

/-! The selected native graph for the OneStrata chronology use case. The
observational and statistical authority to qualify its predictions remains
external. Every scoped arithmetic result is regenerated from selected originals. -/
namespace GeoLean.Proof.OneStrataUseGraph

open GeoLean.Wire GeoLean.Wire.Graph
open ControlledStudyOriginals (Hasher Pinned)
open OneStrataUseSource (CheckedSection Trajectory DescriptiveReport)
open OneStrataAnchorOriginals (Admission Originals)
open OneStrataRegisteredChart (literalAt pin?)

inductive Claim where
  | producer | trajectory | reportedSettings | ashDisclosure | registeredChart
  | anchorScores | reportedUncertainty | conclusion
  deriving DecidableEq

def Claim.name : Claim → String
  | .producer => "producer-originals"
  | .trajectory => "directed-trajectory"
  | .reportedSettings => "reported-settings"
  | .ashDisclosure => "ash-input-disclosure"
  | .registeredChart => "registered-dated-chart"
  | .anchorScores => "anchor-comparisons"
  | .reportedUncertainty => "reported-uncertainty"
  | .conclusion => "scoped-chronology-report"

def Claim.roster : List Claim := [.producer, .trajectory, .reportedSettings, .ashDisclosure,
  .registeredChart, .anchorScores, .reportedUncertainty, .conclusion]

def Claim.parents : Claim → List Claim
  | .producer => []
  | .trajectory => [.producer]
  | .reportedSettings | .ashDisclosure => [.trajectory]
  | .registeredChart => [.producer, .trajectory, .ashDisclosure]
  | .anchorScores => [.reportedSettings, .registeredChart]
  | .reportedUncertainty => [.reportedSettings, .anchorScores]
  | .conclusion => [.trajectory, .ashDisclosure, .anchorScores, .reportedUncertainty]

def auditRoles := ["GL-W39-A04-AUDIT", "GL-W41-A01-AUDIT", "GL-W44-A01-AUDIT"]

def openClaims := ["adopted-physical-datum", "independent-dating-and-training-exclusion",
  "posterior-semantics-and-coverage", "field-qualification", "training-authority"]

structure SourceOriginals where
  workflow : List UInt8
  review : List UInt8
  runProtocol : List UInt8
  observerAttestation : List UInt8
  input : List UInt8
  checkpoint : List UInt8
  implementationSource : List UInt8
  environment : List UInt8
  exposure : List UInt8

private def SourceOriginals.files (source : SourceOriginals) : List (String × List UInt8) :=
  [("workflow", source.workflow), ("producer-review", source.review), ("producer-protocol", source.runProtocol),
    ("observer-attestation", source.observerAttestation), ("producer-input", source.input), ("checkpoint", source.checkpoint),
    ("producer-source", source.implementationSource), ("producer-environment", source.environment), ("exposure", source.exposure)]

structure Inputs where
  source : SourceOriginals
  sectionRequest : List UInt8
  response : List UInt8
  metadata : List UInt8
  ash : List UInt8
  anchors : Originals
  comparisonReport : List UInt8
  forecast : List (String × List UInt8)

private def Inputs.files (inputs : Inputs) : List (String × List UInt8) :=
  inputs.source.files ++ [("section-request", inputs.sectionRequest), ("response", inputs.response),
    ("metadata", inputs.metadata), ("ash-reference", inputs.ash), ("anchor-registration", inputs.anchors.registration),
    ("anchor-registration-report", inputs.anchors.registrationReport), ("anchor-comparison-request", inputs.anchors.comparison),
    ("anchor-protocol", inputs.anchors.protocol), ("anchor-release", inputs.anchors.release),
    ("chronology", inputs.anchors.chronology), ("anchor-comparison-report", inputs.comparisonReport)] ++
    inputs.forecast.map fun (name, raw) => ("forecast." ++ name, raw)

structure Selection where
  request : String
  graph : String
  root : RootSelector
  candidate : String
  environment : String
  workflow : String
  producerReview : String
  comparisonReport : String
  auditDigests : List String

private def nameValue (name : String) : Value := .string name

private def names (items : List String) : Value := .array (items.map nameValue)

private def attachment (hash : Hasher) (raw : List UInt8) : Attachment :=
  ⟨hash raw, raw.length, "application/octets"⟩

def requestDocument (hash : Hasher) (selected : Selection) (permit : Admission) (inputs : Inputs)
    (authorized : List (String × String)) : Value := .object [
  ("format", .string "geolean-onestrata-native-root/1"), ("candidate_sha256", .string selected.candidate),
  ("environment_sha256", .string selected.environment), ("authority_sha256", .string permit.authorityRoot),
  ("claim_graph", .array (Claim.roster.map fun claim => .object [
    ("claim", .string claim.name), ("requires", names (claim.parents.map Claim.name))])),
  ("originals", .array (inputs.files.map fun (role, raw) => .object [
    ("role", .string role), ("bytes", .integer raw.length), ("sha256", .string (hash raw))])),
  ("admitted_dating_originals", .array (authorized.map fun (control, worksheet) => .object [
    ("control_sha256", .string control), ("worksheet_sha256", .string worksheet)])),
  ("audit_roots", .array ((auditRoles.zip selected.auditDigests).map fun (key, digest) =>
    .object [("task", .string key), ("sha256", .string digest)])),
  ("open_claims", names openClaims)]

open GeoLean.Language.V1.Parser in
private def takeKind (kind : TokenKind) : List Token → Option (List Token)
  | first :: rest => if first.kind = kind then some rest else none
  | [] => none

open GeoLean.Language.V1.Parser in
private def skipModuleName : Nat → List Token → Option (List Token)
  | 0, _ => none
  | fuel + 1, tokens => do
    let (_, rest) ← takeIdentifier tokens
    match takeKind (.symbol ".") rest with
    | some remainder => skipModuleName fuel remainder
    | none => some rest

open GeoLean.Language.V1.Parser in
private def workflowArguments (bindings : List (String × String)) (tokens : List Token) : Option (List Token) := do
  let mut remaining := tokens
  for (name, expected) in bindings do
    let afterName ← takeKind (.word name) remaining
    let afterEquals ← takeKind (.symbol "=") afterName
    let rest ← takeKind (.text expected) afterEquals
    if name = "time_axis" then
      remaining := rest
    else
      let afterComma ← takeKind (.symbol ",") rest
      remaining := afterComma
  return remaining

open GeoLean.Language.V1.Parser in
/-- Interpret the source-authored section-check declaration using the shared
lexer. The supported profile is one named selected validation with no
additional declarations, effects or ambient inputs. -/
def workflowMatches (raw : List UInt8) (target : OneStrataUseSource.Request) : Option Unit := do
  guard (raw.length ≤ 4096)
  let tokens ← lex {} raw
  let tokens ← takeKind (.word "language") tokens
  let tokens ← takeKind (.text "1.0") tokens
  let tokens ← takeKind (.symbol ";") tokens
  let tokens ← takeKind (.word "module") tokens
  let tokens ← skipModuleName (tokens.length + 1) tokens
  let tokens ← takeKind (.word "version") tokens
  let tokens ← takeKind (.text "1") tokens
  let tokens ← takeKind (.symbol ";") tokens
  let tokens ← takeKind (.word "let") tokens
  let (binding, tokens) ← takeIdentifier tokens
  let tokens ← takeKind (.symbol "=") tokens
  let tokens ← takeKind (.text target.sectionDigest) tokens
  let tokens ← takeKind (.symbol ";") tokens
  let tokens ← takeKind (.word "validation") tokens
  let (_, tokens) ← takeIdentifier tokens
  let tokens ← takeKind (.symbol "{") tokens
  let tokens ← takeKind (.word "definition") tokens
  let tokens ← takeKind (.symbol "=") tokens
  let tokens ← takeKind (.word "onestrata_section_check") tokens
  let tokens ← takeKind (.symbol "(") tokens
  let tokens ← takeKind (.word "section_digest") tokens
  let tokens ← takeKind (.symbol "=") tokens
  let tokens ← takeKind binding.kind tokens
  let tokens ← takeKind (.symbol ",") tokens
  let tokens ← workflowArguments [("metadata_digest", target.metadataDigest), ("profile_id", target.profile),
    ("release_id", target.release), ("time_axis", target.timeAxis)] tokens
  let tokens ← takeKind (.symbol ")") tokens
  let tokens ← takeKind (.symbol ";") tokens
  let tokens ← takeKind (.symbol "}") tokens
  let [last] := tokens | none
  guard (last.kind = .eof)

private def exposureMatches (hash : Hasher) (limits : Limits) (permit : Admission)
    (source : SourceOriginals) (profile releaseId : String) (reportEntries : Value) : Option Unit := do
  let fields ← Fields.decodeBytes (Fields.object? ["format", "profile_id", "release_id",
    "producer_input_sha256", "checkpoint_sha256", "entries"]) source.exposure limits
  literalAt fields "format" "scicert-onestrata-producer-exposure/1"
  literalAt fields "profile_id" profile
  literalAt fields "release_id" releaseId
  literalAt fields "producer_input_sha256" (hash source.input)
  literalAt fields "checkpoint_sha256" (hash source.checkpoint)
  let declared ← fields.lookup "entries"
  let originalBytes ← (Canonical.canonicalEncode declared limits).toOption
  let reportBytes ← (Canonical.canonicalEncode reportEntries limits).toOption
  guard (originalBytes = reportBytes)
  let rows ← Fields.array? (Fields.object? ["role", "family", "source_sha256"]) declared
  let records ← rows.mapM fun row => do
    let role ← row.lookup "role" >>= OneStrataRegisteredChart.label?
    let family ← row.lookup "family" >>= OneStrataRegisteredChart.label?
    let digest ← row.lookup "source_sha256" >>= pin?
    guard (["training", "tuning", "inference_input"].contains role && permit.exposedFamilies.contains family &&
      permit.exposedDigests.contains digest && !permit.restrictedDigests.contains digest)
    return (role, family, digest)
  guard records.Nodup

private def reviewMatches (hash : Hasher) (limits : Limits) (selected : Selection) (permit : Admission)
    (source : SourceOriginals) (profile releaseId : String) : Option Unit := do
  guard (Pinned hash source.workflow selected.workflow ∧ Pinned hash source.review selected.producerReview ∧
    Pinned hash source.runProtocol permit.producerProtocol ∧ Pinned hash source.observerAttestation permit.observerAttestation)
  let .object report ← Fields.decodeBytes some source.review limits | none
  literalAt report "format" "scicert-onestrata-producer-run-review/1"
  literalAt report "status" "AUTHENTICATED"
  literalAt report "task" "PILOT-ONESTRATA-R01"
  literalAt report "profile_id" profile
  literalAt report "release_id" releaseId
  let measured := [("producer_input_sha256", source.input), ("checkpoint_sha256", source.checkpoint),
    ("producer_source_sha256", source.implementationSource), ("producer_environment_sha256", source.environment),
    ("exposure_sha256", source.exposure)]
  measured.forM fun (key, raw) => do
    let pin ← report.lookup key >>= pin?
    guard (Pinned hash raw pin ∧ !permit.restrictedDigests.contains pin)
  [("registration_sha256", permit.registrationDigest), ("protocol_sha256", permit.producerProtocol),
    ("trust_snapshot_sha256", permit.authorityRoot), ("section_sha256", permit.sectionDigest),
    ("metadata_sha256", permit.metadataDigest), ("section_request_sha256", permit.requestDigest),
    ("observer_attestation_sha256", permit.observerAttestation), ("producer", permit.producer.name),
    ("observer", permit.observer.name)].forM fun (key, declared) => literalAt report key declared
  exposureMatches hash limits permit source profile releaseId (← report.lookup "exposure_entries")
  let flagKeys := ["producer_training_exclusion_established", "field_independence_established", "empirical_accuracy_established",
    "interval_coverage_established", "physical_validation_established", "field_qualification_established"]
  guard (report.lookup "producer_execution_established" = some (.bool true) ∧
    report.lookup "checkpoint_bytes_bound" = some (.bool true) ∧
    report.lookup "started_at" = some (.integer permit.producerStarted) ∧
    report.lookup "attested_at" = some (.integer permit.producerAttested) ∧
    flagKeys.all (fun key => report.lookup key == some (.bool false)))

structure Results where
  trajectory : Trajectory
  descriptive : DescriptiveReport
  disclosed : List OneStrataReference.BedDisclosure
  scored : List OneStrataAnchorOriginals.Comparison

def Results.status (results : Results) : String :=
  if results.trajectory.passes then OneStrataAnchorReports.status results.scored else "REJECTED"

private def qValue (value : ℚ) : Value := .string (s!"{value.num}/{value.den}")

private def claimResult (results : Results) : Claim → Value
  | .producer => .string "host-admitted-originals-bound"
  | .trajectory => .object [("passes", .bool results.trajectory.passes),
    ("raw_reversals", .array (results.trajectory.rawReversals.map fun index => .integer index)),
    ("window_misses", .array (results.trajectory.windowMisses.map fun index => .integer index))]
  | .reportedSettings => .object [("reported_alpha", qValue results.descriptive.settings.intervalAlpha),
    ("source_positions", .integer results.descriptive.rows.length)]
  | .ashDisclosure => .array (results.disclosed.map fun row => .object [("bed", .integer row.sample.bed),
    ("input_markers", .array (row.possibleInputMatches.map fun marker => .integer marker.position))])
  | .registeredChart => .array (results.scored.map fun row => .object
    [("control", .string row.control), ("depth_m", qValue row.depth), ("contact_record_sha256", .string row.controlDigest)])
  | .anchorScores => .string (OneStrataAnchorReports.status results.scored)
  | .reportedUncertainty => .string "reporting-only"
  | .conclusion => .object [("status", .string results.status), ("open_claims", names openClaims)]

private def Claim.inputRoles (claim : Claim) (inputs : Inputs) : List String :=
  match claim with
  | .producer => inputs.source.files.map Prod.fst ++ ["section-request", "response", "metadata"]
  | .trajectory => ["response", "metadata"]
  | .reportedSettings => ["response", "metadata"]
  | .ashDisclosure => ["ash-reference", "response"]
  | .registeredChart => ["anchor-registration", "anchor-protocol", "anchor-release", "chronology"] ++
    inputs.forecast.map (fun (name, _) => "forecast." ++ name)
  | .anchorScores => ["anchor-registration-report", "anchor-comparison-request", "anchor-comparison-report"]
  | .reportedUncertainty | .conclusion => []

def expectedPacket (hash : Hasher) (selected : Selection) (request : List UInt8) (inputs : Inputs)
    (audits : List (List UInt8)) (authorized : List (List UInt8)) (results : Results) : Option Packet := do
  let available := inputs.files
  let step (prior : List (Claim × Entry)) (claim : Claim) := do
    let parents ← claim.parents.mapM (fun parent => prior.lookup parent)
    let rawInputs ← (claim.inputRoles inputs).mapM fun name => available.lookup name
    let actual := if claim = .registeredChart then rawInputs ++ authorized else rawInputs
    let actual := if claim = .conclusion then request :: audits else actual
    let payload := Value.object [("claim", .string claim.name), ("request_sha256", .string selected.request),
      ("predecessors", .array (parents.map fun parent => refValue (entryRef parent))),
      ("originals", .array (actual.map fun bytes => attachmentValue (attachment hash bytes))),
      ("result", claimResult results claim)]
    let kind := if claim = .conclusion then "certificate" else "evidence"
    let entry : Entry := ⟨"", ⟨kind, "0.2", payload⟩⟩
    return prior ++ [(claim, { entry with digest := hash (hashRequest entry).preimage })]
  let entries ← Claim.roster.foldlM step []
  let final ← entries.lookup .conclusion
  let attachments := (request :: audits ++ available.map Prod.snd ++ authorized).map (attachment hash)
  return ⟨entries.map Prod.snd, [entryRef final], attachments.eraseDups⟩

private def canonicalMatches (limits : Limits) (raw : List UInt8) (expected : Value) : Bool :=
  match Canonical.canonicalEncode expected limits, Canonical.canonicalizeBytes raw limits with
  | .ok first, .ok second => first == second
  | _, _ => false

structure Science (hash : Hasher) (selected : Selection) (permit : Admission) (inputs : Inputs) (limits : Limits) where
  checkedSection : CheckedSection hash permit.requestDigest inputs.sectionRequest inputs.response inputs.metadata limits
  workflowRead : workflowMatches inputs.source.workflow checkedSection.target = some ()
  trajectory : Trajectory
  trajectoryRead : checkedSection.trajectory = some trajectory
  descriptive : DescriptiveReport
  descriptiveRead : checkedSection.descriptive = some descriptive
  reference : OneStrataReference.CheckedReference checkedSection inputs.ash
  anchors : OneStrataAnchorOriginals.CheckedAnchors hash permit inputs.anchors
  reports : OneStrataAnchorReports.CheckedReports anchors inputs.comparisonReport selected.comparisonReport limits

def Science.results {hash selected permit inputs limits} (science : Science hash selected permit inputs limits) : Results :=
  ⟨science.trajectory, science.descriptive, science.reference.disclosure, science.anchors.comparisons⟩

structure CheckedRoot (hash : Hasher) (selected : Selection) (permit : Admission) (request graph : List UInt8)
    (limits : Limits) (inventory : InventoryWitness) (inputs : Inputs) (audits : List (List UInt8)) where
  requestPinned : Pinned hash request selected.request
  graphPinned : Pinned hash graph selected.graph
  root : ConfirmedRoot hash graph limits selected.root inventory 4096
  science : Science hash selected permit inputs limits
  authorized : List (String × String)
  exactRequest : canonicalMatches limits request (requestDocument hash selected permit inputs authorized) = true
  protectedOriginals : List (String × List UInt8)
  protectedRoster : protectedOriginals.map Prod.fst = (authorized.flatMap fun (control, worksheet) => [control, worksheet]).eraseDups
  protectedPinned : ∀ item ∈ protectedOriginals, Pinned hash item.2 item.1
  expected : Packet
  synthesis : expectedPacket hash selected request inputs audits (protectedOriginals.map Prod.snd) science.results = some expected
  exactGraph : canonicalMatches limits graph (packetValue expected) = true

def replay (hash : Hasher) (selected : Selection) (permit : Admission) (limits : Limits)
    (request graph : List UInt8) (inventory : InventoryWitness) (inputs : Inputs)
    (audits : List (List UInt8)) (readDated : String → Option (List UInt8)) :
    Option (CheckedRoot hash selected permit request graph limits inventory inputs audits) := do
  let .isTrue requestPinned := inferInstanceAs (Decidable (Pinned hash request selected.request)) | none
  let .isTrue graphPinned := inferInstanceAs (Decidable (Pinned hash graph selected.graph)) | none
  guard ([selected.candidate, selected.environment, selected.request, selected.graph,
    selected.workflow, selected.producerReview, selected.comparisonReport].all fun pin =>
      digestSyntax pin && !permit.restrictedDigests.contains pin)
  guard (auditRoles.length = audits.length ∧ audits.length = selected.auditDigests.length ∧
    selected.auditDigests.Nodup ∧ (inputs.files.map Prod.fst).Nodup)
  guard ((selected.auditDigests.zip audits).all fun (pin, original) =>
    !permit.restrictedDigests.contains pin && decide (Pinned hash original pin))
  guard (inputs.files.all fun (_, raw) => !raw.isEmpty && digestSyntax (hash raw) &&
    !permit.restrictedDigests.contains (hash raw))
  let root ← (confirmPacketRoot hash graph limits selected.root inventory).toOption
  let checkedSection ← OneStrataUseSource.bind hash permit.requestDigest inputs.sectionRequest inputs.response inputs.metadata limits
  let .isTrue workflowRead := inferInstanceAs (Decidable
    (workflowMatches inputs.source.workflow checkedSection.target = some ())) | none
  reviewMatches hash limits selected permit inputs.source checkedSection.target.profile checkedSection.target.release
  let ⟨trajectory, trajectoryRead⟩ ← checkedSection.trajectory.attach
  let ⟨descriptive, descriptiveRead⟩ ← checkedSection.descriptive.attach
  let reference ← OneStrataReference.bind checkedSection inputs.ash
  let readForecast := fun pin => (inputs.forecast.find? fun (_, raw) => hash raw == pin).map Prod.snd
  let allowed ← OneStrataAnchorOriginals.allowedDatedOriginals checkedSection permit inputs.anchors readForecast
  let .isTrue exactRequest := inferInstanceAs (Decidable
    (canonicalMatches limits request (requestDocument hash selected permit inputs allowed) = true)) | none
  let protectedPins := (allowed.flatMap fun (control, worksheet) => [control, worksheet]).eraseDups
  let publicPins := [selected.request, selected.graph] ++ selected.auditDigests ++ inputs.files.map (fun (_, raw) => hash raw)
  guard (protectedPins.all (fun pin => !publicPins.contains pin))
  let protectedOriginals ← protectedPins.mapM fun pin => do
    let bytes ← readDated pin
    guard (Pinned hash bytes pin)
    return (pin, bytes)
  let .isTrue protectedRoster := inferInstanceAs (Decidable (protectedOriginals.map Prod.fst = protectedPins)) | none
  let .isTrue protectedPinned := inferInstanceAs
    (Decidable (∀ item ∈ protectedOriginals, Pinned hash item.2 item.1)) | none
  let anchors ← OneStrataAnchorOriginals.compareOriginals checkedSection permit inputs.anchors readForecast (fun pin => protectedOriginals.lookup pin)
  let reports ← OneStrataAnchorReports.bindOriginals anchors inputs.comparisonReport selected.comparisonReport limits
  let science : Science hash selected permit inputs limits :=
    ⟨checkedSection, workflowRead, trajectory, trajectoryRead, descriptive, descriptiveRead, reference, anchors, reports⟩
  let ⟨expected, synthesis⟩ ← (expectedPacket hash selected request inputs audits (protectedOriginals.map Prod.snd) science.results).attach
  let .isTrue exactGraph := inferInstanceAs (Decidable (canonicalMatches limits graph (packetValue expected) = true)) | none
  return ⟨requestPinned, graphPinned, root, science, allowed, exactRequest, protectedOriginals, protectedRoster, protectedPinned,
    expected, synthesis, exactGraph⟩

theorem CheckedRoot.originals {hash selected permit request graph limits inventory inputs audits}
    (checked : CheckedRoot hash selected permit request graph limits inventory inputs audits) :
    Pinned hash request selected.request ∧ Pinned hash graph selected.graph ∧
    AdmissibleRoot checked.root.view.packet selected.root 4096 ∧
    ObjectsHashBound hash checked.root.view.packet.objects ∧
    workflowMatches inputs.source.workflow checked.science.checkedSection.target = some () ∧
    (∀ item ∈ checked.protectedOriginals, Pinned hash item.2 item.1) ∧
    canonicalMatches limits request (requestDocument hash selected permit inputs checked.authorized) = true ∧
    expectedPacket hash selected request inputs audits (checked.protectedOriginals.map Prod.snd) checked.science.results = some checked.expected ∧
    canonicalMatches limits graph (packetValue checked.expected) = true :=
  ⟨checked.requestPinned, checked.graphPinned, checked.root.source.2.2.1, checked.root.objectHashes,
    checked.science.workflowRead, checked.protectedPinned, checked.exactRequest, checked.synthesis, checked.exactGraph⟩

theorem Results.adverse_anchor_preserved (results : Results) {row : OneStrataAnchorOriginals.Comparison}
    (present : row ∈ results.scored) (adverse : OneStrataAnchorReports.Comparison.adverse row = true) :
    results.status = "REJECTED" := by
  unfold Results.status
  split
  · exact (OneStrataAnchorReports.status_rejected_iff _).2 ⟨row, present, adverse⟩
  · rfl

end GeoLean.Proof.OneStrataUseGraph

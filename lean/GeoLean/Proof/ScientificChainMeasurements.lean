import GeoLean.Proof.ScientificChainSource
import GeoLean.Scientific.MeasureSource
import GeoLean.Wire.CanonicalEncoding

/-! Exact measurement records for the original scientific-chain profile.
Byte correspondence checks preserve acquisition roles and never assert physical independence. -/
namespace GeoLean.Proof.ScientificChainMeasurements

open GeoLean.Wire GeoLean.Wire.Fields GeoLean.Proof.ScientificChainSource
open GeoLean.Proof.ControlledStudyOriginals (Hasher Pinned)

inductive Representation where
  | raw | canonical | measurement
  deriving DecidableEq

private def representation? : Value → Option Representation
  | .string "raw-bytes/v1" => some .raw
  | .string "canonical-json/v1" => some .canonical
  | .string "measurement-record-json/v1" => some .measurement
  | _ => none

structure Attachment where
  digest : String
  bytes : Nat
  representation : Representation

private def attachment? (value : Value) : Option Attachment := do
  let fields ← object? ["format", "sha256", "bytes", "representation"] value
  literal? "scicert-bounded-acquisition-content/0.1" (← field? fields "format")
  let .string digest ← field? fields "sha256" | none
  unless Graph.digestSyntax digest do none
  some ⟨digest, ← natural? (1024 * 1024) (← field? fields "bytes"),
    ← representation? (← field? fields "representation")⟩

inductive Role where
  | dated | fossil | climateProxy
  deriving DecidableEq

private inductive RecordRole where
  | dated | fossil

private def RecordRole.output : RecordRole → Role
  | .dated => .dated
  | .fossil => .fossil

private def requiredKeys : RecordRole → List String
  | .dated => ["control_id", "depth", "age_interval", "calibration_group"]
  | .fossil => ["observation_id", "process_id", "specimen_group", "site_group", "deposit", "laboratory",
    "instrument", "preservation_regime", "recovered", "observed_count_interval",
    "observed_class_distribution", "source_family"]

private def idKey : RecordRole → String
  | .dated => "control_id"
  | .fossil => "observation_id"

private def measurementFormat : RecordRole → String
  | .dated => "scicert-dated-control-measurement/1"
  | .fossil => "scicert-fossil-observation-measurement/1"

structure Observation where
  role : Role
  id : String
  partition : String
  expected : Value
  attachment : Option Attachment

private def observation? (role : RecordRole) (axis : Option Value) (value : Value) : Option Observation := do
  let .object fields := value | none
  let .string id ← field? fields (idKey role) | none
  let .string partition ← field? fields "partition" | none
  unless !id.isEmpty && (partition == "withheld" || partition == "calibration") do none
  let expected ← (requiredKeys role).mapM fun key => do some (key, ← field? fields key)
  let header := [("format", Value.string (measurementFormat role))]
  let header := match role, axis with
    | .dated, some frame => header ++ [("time_axis", frame)]
    | _, _ => header
  let descriptor ← (field? fields "acquisition_attachment").mapM attachment?
  some ⟨role.output, id, partition, .object (header ++ expected), descriptor⟩

def observations? (value : Value) : Option (List Observation) := do
  let documents ← supportingDocuments? value
  let .object dated := documents.chronology | none
  let axis ← field? dated "time_axis"
  let .array datedRows ← field? dated "dated_controls" | none
  let fossil ← FossilObservationSource.documentFields? documents.fossils
  let .array fossilRows ← field? fossil "observations" | none
  unless 1 ≤ datedRows.length && datedRows.length ≤ 256 && 2 ≤ fossilRows.length && fossilRows.length ≤ 256 do none
  let datedRows ← datedRows.mapM (observation? .dated (some axis))
  let fossilRows ← fossilRows.mapM (observation? .fossil none)
  unless (datedRows.map Observation.id).Nodup && (fossilRows.map Observation.id).Nodup do none
  some (datedRows ++ fossilRows)

abbrev Originals := List (String × List UInt8)

structure Content where
  rawDigest : String
  canonicalDigest : Option String
  measurement : Bool

def Content.identities (content : Content) : List String :=
  (content.rawDigest :: content.canonicalDigest.toList).dedup

structure Row where
  role : Role
  id : String
  partition : String
  content : Option Content

def Row.measurement (row : Row) : Bool :=
  row.content.any Content.measurement

private def Row.identities (row : Row) : List String :=
  (row.content.map Content.identities).getD []

private def compareAttachment? (hash : Hasher) (limits : Limits) (originals : Originals)
    (expected : Value) (selected : Attachment) : Option Content := do
  let bytes ← originals.lookup selected.digest
  unless bytes.length == selected.bytes && hash bytes == selected.digest do none
  if selected.representation = .raw then return ⟨selected.digest, none, false⟩
  let document ← decodeBytes some bytes limits
  let canonical ← (Canonical.canonicalEncode document limits).toOption
  let identity := hash canonical
  unless Graph.digestSyntax identity do none
  let measurement := selected.representation == .measurement
  if measurement then
    let expected ← (Canonical.canonicalEncode expected limits).toOption
    unless canonical == expected do none
  return ⟨selected.digest, some identity, measurement⟩

private def checkRows? (hash : Hasher) (limits : Limits) (originals : Originals)
    (observations : List Observation) : Option (List Row) := do
  let referenced := (observations.filterMap (fun observation => observation.attachment.map Attachment.digest)).dedup
  let supplied := originals.map Prod.fst
  unless List.Perm supplied referenced do none
  let rows ← observations.mapM fun observation => do
    let content ← observation.attachment.mapM (compareAttachment? hash limits originals observation.expected)
    some (Row.mk observation.role observation.id observation.partition content)
  let identities := rows.flatMap fun row => row.identities.map fun identity => (identity, row.partition)
  let calibration := (identities.filter fun (_, split) => split == "calibration").map Prod.fst
  let withheld := (identities.filter fun (_, split) => split == "withheld").map Prod.fst
  if withheld.all (fun identity => !calibration.contains identity) then some rows else none

structure ClimateContext where
  required : Bool
  id : String
  quantity : String
  timeDatum : String
  age : ℚ
  observedValue : ℚ
  observationError : ℚ
  horizonStart : ℚ
  horizonFinish : ℚ
  propagatesForcing : Bool

def climateContext {hash selected source request limits bits physics}
    {checked : Checked hash selected source request limits bits} (result : CheckedInvestigation checked physics) :
    ClimateContext :=
  let history := result.history.projection
  ⟨checked.requiresClimateProxy, history.heldOutId, history.heldOutProxy, checked.claim.horizon.source,
    result.forcing.projection.heldOut.time, history.heldOutObservation.observedValue,
    history.heldOutObservation.observationError, checked.claim.horizon.start,
    checked.claim.horizon.finish, checked.claim.propagation.isSome⟩

structure ClimateProxy where
  row : Row
  support : String
  timeDatum : String
  age : GeoLean.UQ.HistoricalUQ.Interval
  ageWindow : Bool
  observedModelInterval : GeoLean.UQ.HistoricalUQ.Interval

structure Projection where
  rows : List Row
  climateProxy : Option ClimateProxy

private def canonicalRational (value : ℚ) : Value :=
  .string (toString value.num ++ "/" ++ toString value.den)

/-- Match the producer's stripped Unicode support label, including record separators. -/
private def boundarySpace (char : Char) : Bool :=
  let n := char.toNat
  (0x09 ≤ n && n ≤ 0x0D) || (0x1C ≤ n && n ≤ 0x20) || n == 0x85 || n == 0xA0 || n == 0x1680 ||
    (0x2000 ≤ n && n ≤ 0x200A) || n == 0x2028 || n == 0x2029 || n == 0x202F || n == 0x205F || n == 0x3000

private def climateObservation? (bits : Nat) (context : ClimateContext) (wire : Value) :
    Option (String × GeoLean.UQ.HistoricalUQ.Interval × Bool × Observation) := do
  let keys := ["support", "time_unit", "reading_unit", "model_unit", "acquisition_attachment"]
  let fields ← (object? keys wire).orElse fun _ => object? ("age_window" :: keys) wire
  let .string support ← field? fields "support" | none
  unless !support.isEmpty && support.length ≤ 160 &&
      support.toList.head?.all (fun c => !boundarySpace c) &&
      support.toList.getLast?.all (fun c => !boundarySpace c) do none
  literal? "s" (← field? fields "time_unit")
  let rawReading ← field? fields "reading_unit"
  let reading ← GeoLean.Scientific.MeasureSource.unit? bits rawReading
  let model ← GeoLean.Scientific.MeasureSource.unit? bits (← field? fields "model_unit")
  let selectedAge : Option (GeoLean.UQ.HistoricalUQ.Interval × Bool) := match field? fields "age_window" with
    | none => some (⟨context.age, context.age⟩, false)
    | some dates => do
      guard context.propagatesForcing
      let [lower, upper] ← array? (rational? bits) dates | none
      guard (context.horizonStart ≤ lower ∧ lower ≤ upper ∧ upper ≤ context.horizonFinish)
      return (⟨lower, upper⟩, true)
  let (age, window) ← selectedAge
  if same : model.type = reading.type then
    unless 0 ≤ context.observationError do none
    let value := (GeoLean.Scientific.Measures.convertQ model reading same ⟨context.observedValue⟩).value
    let radius := context.observationError * model.scale / reading.scale
    let expected : Value := .object [
      ("format", .string "scicert-bounded-channel-observation/4"), ("channel", .string context.id),
      ("quantity", .string context.quantity), ("support", .string support), ("time_unit", .string "s"),
      ("time_datum", .string context.timeDatum),
      ("age", .array [canonicalRational age.lower, canonicalRational age.upper]), ("unit", rawReading),
      ("value", canonicalRational value), ("absolute_error", canonicalRational radius)]
    let attachment ← attachment? (← field? fields "acquisition_attachment")
    unless attachment.representation == .measurement do none
    some (support, age, window, ⟨.climateProxy, context.id, "withheld", expected, some attachment⟩)
  else none

/-- Decode one point observation at the selected forcing time. The exact raw and
    canonical identities must be disjoint from every other acquisition. -/
def replay? (hash : Hasher) (limits : Limits) (bits : Nat) (originals : Originals)
    (context : ClimateContext) (value : Value) : Option Projection := do
  let base ← observations? value
  let .object fields := value | none
  match field? fields "climate_proxy" with
  | none =>
    if context.required then none
    else return ⟨← checkRows? hash limits originals base, none⟩
  | some wire => do
    let (support, age, window, observation) ← climateObservation? bits context wire
    let rows ← checkRows? hash limits originals (base ++ [observation])
    let row ← rows.getLast?
    let previous := rows.dropLast.flatMap Row.identities
    unless row.role == .climateProxy && row.measurement &&
        row.identities.all (fun identity => !previous.contains identity) do none
    let interval := ⟨context.observedValue - context.observationError,
      context.observedValue + context.observationError⟩
    return ⟨rows, some ⟨row, support, context.timeDatum, age, window, interval⟩⟩

theorem complete_iff (rows : List Row) :
    rows.all Row.measurement = true ↔ ∀ row ∈ rows, row.measurement = true :=
  List.all_eq_true

structure CheckedAcquisitions {hash selected source request limits bits physics}
    {checked : Checked hash selected source request limits bits}
    (result : CheckedInvestigation checked physics) (originals : Originals) where
  projection : Projection
  original : decodeBytes (replay? hash limits bits originals (climateContext result)) source limits = some projection
  requiredCoverage : checked.requiresMeasurements = true → projection.rows.all Row.measurement = true

def CheckedAcquisitions.rows {hash selected source request limits bits physics originals}
    {checked : Checked hash selected source request limits bits} {result : CheckedInvestigation checked physics}
    (acquisitions : CheckedAcquisitions result originals) : List Row :=
  acquisitions.projection.rows

def bindAcquisitions {hash selected source request limits bits physics}
    {checked : Checked hash selected source request limits bits}
    (result : CheckedInvestigation checked physics) (originals : Originals) :
    Option (CheckedAcquisitions result originals) := do
  let ⟨projection, original⟩ ← (decodeBytes (replay? hash limits bits originals (climateContext result)) source limits).attach
  if required : checked.requiresMeasurements = true → projection.rows.all Row.measurement = true then
    some ⟨projection, original, required⟩
  else none

theorem CheckedAcquisitions.source_meaning {hash selected source request limits bits physics originals}
    {checked : Checked hash selected source request limits bits} {result : CheckedInvestigation checked physics}
    (acquisitions : CheckedAcquisitions result originals) :
    Pinned hash source checked.declared.source ∧
    (∃ document, Grammar.ByteDocument source document ∧ Grammar.Admissible limits source document ∧
      replay? hash limits bits originals (climateContext result) document = some acquisitions.projection) ∧
    (checked.requiresMeasurements = true → ∀ row ∈ acquisitions.rows, row.measurement = true) :=
  ⟨checked.sourcePinned, decodeBytes_sound acquisitions.original,
    fun required => (complete_iff _).mp (acquisitions.requiredCoverage required)⟩

/-- A verified measurement record can discharge only the original-measurement
    premise of the same request. All other scientific checks remain in force. -/
def measuredChecks {hash selected source request limits bits physicsOriginal originals}
    {checked : Checked hash selected source request limits bits} (result : CheckedInvestigation checked physicsOriginal)
    (acquisitions : CheckedAcquisitions result originals) : List (ScientificObligation × Bool) :=
  result.checks.map fun (name, satisfied) =>
    (name, if name = .originalMeasurementBinding then satisfied || acquisitions.rows.all Row.measurement else satisfied)

def measuredObligations {hash selected source request limits bits physicsOriginal originals}
    {checked : Checked hash selected source request limits bits} (result : CheckedInvestigation checked physicsOriginal)
    (acquisitions : CheckedAcquisitions result originals) : List ScientificObligation :=
  (measuredChecks result acquisitions).filterMap fun (name, satisfied) => if satisfied then none else some name

def measuredEligible {hash selected source request limits bits physicsOriginal originals}
    {checked : Checked hash selected source request limits bits} (result : CheckedInvestigation checked physicsOriginal)
    (acquisitions : CheckedAcquisitions result originals) (purpose : RewardScope) : Bool :=
  purpose == .conditionalFeedback && (measuredChecks result acquisitions).all Prod.snd

theorem measuredEligible_iff {hash selected source request limits bits physicsOriginal originals}
    {checked : Checked hash selected source request limits bits} (result : CheckedInvestigation checked physicsOriginal)
    (acquisitions : CheckedAcquisitions result originals) (purpose : RewardScope) :
    measuredEligible result acquisitions purpose = true ↔
      purpose = .conditionalFeedback ∧ (∀ row ∈ measuredChecks result acquisitions, row.2 = true) := by
  simp [measuredEligible, List.all_eq_true]

#print axioms CheckedAcquisitions.source_meaning
#print axioms measuredEligible_iff

end GeoLean.Proof.ScientificChainMeasurements

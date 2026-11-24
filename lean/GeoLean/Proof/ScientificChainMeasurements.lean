import GeoLean.Proof.ScientificChainSource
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
  | dated | fossil
  deriving DecidableEq

private def requiredKeys : Role → List String
  | .dated => ["control_id", "depth", "age_interval", "calibration_group"]
  | .fossil => ["observation_id", "process_id", "specimen_group", "site_group", "deposit", "laboratory",
    "instrument", "preservation_regime", "recovered", "observed_count_interval",
    "observed_class_distribution", "source_family"]

private def idKey : Role → String
  | .dated => "control_id"
  | .fossil => "observation_id"

private def measurementFormat : Role → String
  | .dated => "scicert-dated-control-measurement/1"
  | .fossil => "scicert-fossil-observation-measurement/1"

structure Observation where
  role : Role
  id : String
  partition : String
  expected : Value
  attachment : Option Attachment

private def observation? (role : Role) (axis : Option Value) (value : Value) : Option Observation := do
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
  some ⟨role, id, partition, .object (header ++ expected), descriptor⟩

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
  let identities := rows.flatMap fun row =>
    ((row.content.map Content.identities).getD []).map fun identity => (identity, row.partition)
  let calibration := (identities.filter fun (_, split) => split == "calibration").map Prod.fst
  let withheld := (identities.filter fun (_, split) => split == "withheld").map Prod.fst
  if withheld.all (fun identity => !calibration.contains identity) then some rows else none

def replay? (hash : Hasher) (limits : Limits) (originals : Originals) (value : Value) : Option (List Row) :=
  (observations? value).bind (checkRows? hash limits originals)

theorem complete_iff (rows : List Row) :
    rows.all Row.measurement = true ↔ ∀ row ∈ rows, row.measurement = true :=
  List.all_eq_true

structure CheckedAcquisitions {hash selected source request limits bits}
    (checked : Checked hash selected source request limits bits) (originals : Originals) where
  rows : List Row
  original : decodeBytes (replay? hash limits originals) source limits = some rows
  requiredCoverage : checked.requiresMeasurements = true → rows.all Row.measurement = true

def bindAcquisitions {hash selected source request limits bits}
    (checked : Checked hash selected source request limits bits) (originals : Originals) :
    Option (CheckedAcquisitions checked originals) := do
  let ⟨rows, original⟩ ← (decodeBytes (replay? hash limits originals) source limits).attach
  if required : checked.requiresMeasurements = true → rows.all Row.measurement = true then
    some ⟨rows, original, required⟩
  else none

theorem CheckedAcquisitions.source_meaning {hash selected source request limits bits originals}
    {checked : Checked hash selected source request limits bits} (acquisitions : CheckedAcquisitions checked originals) :
    Pinned hash source checked.declared.source ∧
    (∃ document, Grammar.ByteDocument source document ∧ Grammar.Admissible limits source document ∧
      replay? hash limits originals document = some acquisitions.rows) ∧
    (checked.requiresMeasurements = true → ∀ row ∈ acquisitions.rows, row.measurement = true) :=
  ⟨checked.sourcePinned, decodeBytes_sound acquisitions.original,
    fun required => (complete_iff _).mp (acquisitions.requiredCoverage required)⟩

/-- A verified measurement record can discharge only the original-measurement
    premise of the same request. All other scientific checks remain in force. -/
def measuredChecks {hash selected source request limits bits physicsOriginal originals}
    {checked : Checked hash selected source request limits bits} (result : CheckedInvestigation checked physicsOriginal)
    (acquisitions : CheckedAcquisitions checked originals) : List (ScientificObligation × Bool) :=
  result.checks.map fun (name, satisfied) =>
    (name, if name = .originalMeasurementBinding then satisfied || acquisitions.rows.all Row.measurement else satisfied)

def measuredObligations {hash selected source request limits bits physicsOriginal originals}
    {checked : Checked hash selected source request limits bits} (result : CheckedInvestigation checked physicsOriginal)
    (acquisitions : CheckedAcquisitions checked originals) : List ScientificObligation :=
  (measuredChecks result acquisitions).filterMap fun (name, satisfied) => if satisfied then none else some name

def measuredEligible {hash selected source request limits bits physicsOriginal originals}
    {checked : Checked hash selected source request limits bits} (result : CheckedInvestigation checked physicsOriginal)
    (acquisitions : CheckedAcquisitions checked originals) (purpose : RewardScope) : Bool :=
  purpose == .conditionalFeedback && (measuredChecks result acquisitions).all Prod.snd

theorem measuredEligible_iff {hash selected source request limits bits physicsOriginal originals}
    {checked : Checked hash selected source request limits bits} (result : CheckedInvestigation checked physicsOriginal)
    (acquisitions : CheckedAcquisitions checked originals) (purpose : RewardScope) :
    measuredEligible result acquisitions purpose = true ↔
      purpose = .conditionalFeedback ∧ (∀ row ∈ measuredChecks result acquisitions, row.2 = true) := by
  simp [measuredEligible, List.all_eq_true]

#print axioms CheckedAcquisitions.source_meaning
#print axioms measuredEligible_iff

end GeoLean.Proof.ScientificChainMeasurements

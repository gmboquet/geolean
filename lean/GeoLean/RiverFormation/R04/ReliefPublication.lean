import GeoLean.RiverFormation.R04.ReliefOriginals

/-! Consume the installed R04 proof-input publication under independent host selection.
The host measures each original byte digest and supplies its approved candidate, manifest,
selection, proof request and trust snapshot, including any unavailable digests. -/
namespace GeoLean.RiverFormation.R04.ReliefPublication

open GeoLean.Wire GeoLean.Wire.Fields

abbrev Original := ReliefOriginals.Original

structure Candidate where
  source : String
  build : String
  registry : String
  deriving DecidableEq

structure Approval where
  manifest : String
  selection : String
  proofRequest : String
  candidate : Candidate
  trustSnapshot : String
  unavailable : List String := []

structure Documents where
  manifest : Original
  selection : Original
  proofRequest : Original
  projectionSource : Original
  relief : ReliefOriginals.Documents

private def Documents.requestRoles (documents : Documents) : List (String × Original) :=
  [("proof_request", documents.proofRequest), ("relief_request", documents.relief.request),
   ("clock", documents.relief.clock), ("history", documents.relief.history), ("accelerated_candidate", documents.relief.candidate)]

private def Documents.roles (documents : Documents) : List (String × Original) :=
  documents.requestRoles ++ [("publication_selection", documents.selection), ("projection_source", documents.projectionSource),
    ("relief_report", documents.relief.report)]

def Documents.pins (documents : Documents) : List String :=
  documents.manifest.measuredDigest :: documents.roles.map (fun row => row.2.measuredDigest)

private def require (condition : Prop) [Decidable condition] : Option Unit :=
  if condition then some () else none

private def exact (fields : List (String × Value)) (name expected : String) : Option Unit :=
  field? fields name >>= literal? expected

private def digest? : Value → Option String
  | .string digest => if Graph.digestSyntax digest then some digest else none
  | _ => none

private def candidate? (value : Value) : Option Candidate := do
  let fields ← object? ["source_digest", "build_digest", "registry_digest"] value
  return ⟨← field? fields "source_digest" >>= digest?, ← field? fields "build_digest" >>= digest?,
    ← field? fields "registry_digest" >>= digest?⟩

private def selectionPath? : Value → Option String
  | .string path => do
    require (0 < path.length ∧ path.length ≤ 1024)
    require (path.toList.all (fun c => decide (' ' ≤ c ∧ c ≤ '~' ∧ c ≠ '\\')) = true)
    require ((path.splitOn "/").all (fun segment => decide (segment ≠ "" ∧ segment ≠ "." ∧ segment ≠ "..")) = true)
    return path
  | _ => none

private def selectionRef? (value : Value) : Option (String × String) := do
  let fields ← object? ["path", "sha256"] value
  return (← field? fields "path" >>= selectionPath?, ← field? fields "sha256" >>= digest?)

private def selection? (approval : Approval) (documents : Documents) (value : Value) : Option Unit := do
  let fields ← object? ["format", "candidate", "originals", "withheld"] value
  exact fields "format" "scicert-river-r04-relief-publication-selection/1"
  let candidate ← field? fields "candidate" >>= candidate?
  require (candidate = approval.candidate)
  let expected := documents.requestRoles
  let sources ← field? fields "originals" >>= object? (expected.map Prod.fst)
  let originals ← expected.mapM fun (role, original) => do
    let selected ← field? sources role >>= selectionRef?
    require (selected.2 = original.measuredDigest)
    return selected
  let withheld ← field? fields "withheld" >>= array? selectionRef?
  let refs := originals ++ withheld
  let withheldPins := withheld.map Prod.snd
  require (withheld.length ≤ 64 ∧ (refs.map Prod.snd).Nodup ∧ (refs.map (fun row => row.1.toLower)).Nodup)
  require (documents.pins.all (fun pin => decide (pin ∉ withheldPins)) = true)

private def proofRequest? (documents : Documents) (maximum : Nat) (value : Value) : Option Unit := do
  let .object fields := value | none
  exact fields "format" "scicert-formal-proof-request/1"
  exact fields "task_id" "PROOF-REQUEST-PILOT-RIVER_FORMATION-R04"
  exact fields "case" "RIVER_FORMATION"
  exact fields "interface" "PILOT-RIVER_FORMATION-R04"
  exact fields "regime_cell" "tectonic_climate_baselevel_and_engineered_changes"
  exact fields "requested_handoff" "GL-PILOT-RIVER_FORMATION-R04-HANDOFF"
  exact fields "scicert_intake_task" "GEOLEAN-IN-PILOT-RIVER_FORMATION-R04"
  let formats ← field? fields "wire_formats" >>= object? ["request", "clock", "forcing", "candidate", "result"]
  exact formats "request" "scicert-river-r04-acceleration-request/1"
  exact formats "clock" "scicert-river-r04-relief-clock/1"
  exact formats "forcing" "scicert-river-r04-forcing-history/1"
  exact formats "candidate" "scicert-river-r04-accelerated-trajectory/1"
  exact formats "result" "scicert-river-r04-physical-relief-enclosure/1"
  let .object builder ← field? fields "source_builder" | none
  exact builder "declaration" "examples.pilots.river_formation.delivery.acceleration_r04.prepare_relief_enclosure"
  exact builder "result_state" "CONDITIONAL_PHYSICAL_RELIEF_ENCLOSURE"
  let .object source ← field? builder "source" | none
  exact source "path" "examples/pilots/river_formation/delivery/acceleration_r04.py"
  exact source "sha256" documents.projectionSource.measuredDigest
  let count ← field? source "bytes" >>= natural? maximum
  require (count = documents.projectionSource.bytes.length ∧ 0 < count)

private def accuracy? : Value → Option ReliefOriginals.Accuracy
  | .string "WITHIN_TOLERANCE" => some .within
  | .string "OPEN" => some .openBound
  | _ => none

private def manifest? (approval : Approval) (documents : Documents) (maximum : Nat) (value : Value) :
    Option ReliefOriginals.Accuracy := do
  let closed := ["native_proof_established", "field_qualification_established"]
  let fields ← object? (["format", "status", "regime", "formal_request_task", "formal_handoff", "formal_intake",
    "candidate", "trust_snapshot", "relief_accuracy_status", "roles", "files"] ++ closed) value
  exact fields "format" "scicert-river-r04-relief-proof-inputs/1"
  exact fields "status" "CONDITIONAL_RELIEF_ORIGINALS_PREPARED"
  exact fields "regime" "tectonic_climate_baselevel_and_engineered_changes"
  exact fields "formal_request_task" "PROOF-REQUEST-PILOT-RIVER_FORMATION-R04"
  exact fields "formal_handoff" "GL-PILOT-RIVER_FORMATION-R04-HANDOFF"
  exact fields "formal_intake" "GEOLEAN-IN-PILOT-RIVER_FORMATION-R04"
  exact fields "trust_snapshot" approval.trustSnapshot
  let candidate ← field? fields "candidate" >>= candidate?
  require (candidate = approval.candidate ∧ closed.all (fun name => field? fields name == some (.bool false)) = true)
  let expected := documents.roles
  let roles ← field? fields "roles" >>= object? (expected.map Prod.fst)
  let files ← field? fields "files" >>= object? (expected.map (fun row => row.2.measuredDigest))
  expected.forM fun (role, original) => do
    let pin := original.measuredDigest
    exact roles role pin
    let ref ← field? files pin >>= object? ["path", "sha256", "bytes"]
    exact ref "sha256" pin
    exact ref "path" ("objects/" ++ String.mk (pin.toList.drop 7))
    let byteCount ← field? ref "bytes" >>= natural? maximum
    require (byteCount = original.bytes.length ∧ 0 < byteCount)
  field? fields "relief_accuracy_status" >>= accuracy?

private def roots? (approval : Approval) (documents : Documents) (limits : ReliefOriginals.Limits) : Option Unit :=
  let pins := documents.pins
  let approved := [approval.candidate.source, approval.candidate.build, approval.candidate.registry, approval.trustSnapshot]
  let total := documents.manifest.bytes.length + (documents.roles.map (fun row => row.2.bytes.length)).sum
  require (approval.manifest = documents.manifest.measuredDigest ∧ approval.selection = documents.selection.measuredDigest ∧
    approval.proofRequest = documents.proofRequest.measuredDigest ∧ pins.Nodup ∧ (pins ++ approved).all Graph.digestSyntax = true ∧
    (pins ++ approved).all (fun pin => decide (pin ∉ approval.unavailable)) = true ∧ total ≤ limits.wire.bytes)

structure Checked (approval : Approval) (documents : Documents) (limits : ReliefOriginals.Limits) where
  relief : ReliefOriginals.Checked documents.relief.pins documents.relief limits
  rootsExact : roots? approval documents limits = some ()
  selectionExact : decodeBytes (selection? approval documents) documents.selection.bytes limits.wire = some ()
  requestExact : decodeBytes (proofRequest? documents limits.wire.bytes) documents.proofRequest.bytes limits.wire = some ()
  manifestExact : decodeBytes (manifest? approval documents limits.wire.bytes) documents.manifest.bytes limits.wire =
    some relief.report.accuracy

inductive Failure where
  | admission | selection | formalRequest | manifest | relief (failure : ReliefOriginals.Failure) | inconsistentAccuracy
  deriving DecidableEq

def check (approval : Approval) (documents : Documents) (limits : ReliefOriginals.Limits) :
    Except Failure (Checked approval documents limits) :=
  match rootsExact : roots? approval documents limits with
  | none => .error .admission
  | some () =>
    match selectionExact : decodeBytes (selection? approval documents) documents.selection.bytes limits.wire with
    | none => .error .selection
    | some () =>
      match requestExact : decodeBytes (proofRequest? documents limits.wire.bytes) documents.proofRequest.bytes limits.wire with
      | none => .error .formalRequest
      | some () =>
        match manifestExact : decodeBytes (manifest? approval documents limits.wire.bytes) documents.manifest.bytes limits.wire with
        | none => .error .manifest
        | some accuracy =>
          match ReliefOriginals.check documents.relief.pins documents.relief limits with
          | .error failure => .error (.relief failure)
          | .ok relief =>
            if status : accuracy = relief.report.accuracy then
              .ok ⟨relief, rootsExact, selectionExact, requestExact, manifestExact.trans (congrArg some status)⟩
            else .error .inconsistentAccuracy

theorem Checked.manifestByteMeaning {approval documents limits} (checked : Checked approval documents limits) :
    ∃ value, Grammar.ByteDocument documents.manifest.bytes value ∧
      Grammar.Admissible limits.wire documents.manifest.bytes value ∧
      manifest? approval documents limits.wire.bytes value = some checked.relief.report.accuracy :=
  decodeBytes_sound checked.manifestExact

theorem Checked.formalRequestByteMeaning {approval documents limits} (checked : Checked approval documents limits) :
    ∃ value, Grammar.ByteDocument documents.proofRequest.bytes value ∧
      Grammar.Admissible limits.wire documents.proofRequest.bytes value ∧
      proofRequest? documents limits.wire.bytes value = some () :=
  decodeBytes_sound checked.requestExact

end GeoLean.RiverFormation.R04.ReliefPublication

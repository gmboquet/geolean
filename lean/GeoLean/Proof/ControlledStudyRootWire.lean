import GeoLean.Proof.ControlledStudyCoupledRoot

namespace GeoLean.Proof.ControlledStudyRootWire

open GeoLean.Wire GeoLean.Wire.Fields GeoLean.Wire.Graph
open GeoLean.Proof.ControlledStudy (Branch Scope Handoff)
open GeoLean.Proof.ControlledStudyOriginals (Selection Originals Hasher)
open GeoLean.Proof.ControlledStudyCoupledRoot (Inputs OriginalPin BranchSelection RequestProjection Requested)

def format : String := "scicert-w48-controlled-study-root-request/1"
def requestLimits : Limits := {bytes := 1024 * 1024, depth := 24, nodes := 100000}
private def maximumOriginalBytes : Nat := 64 * 1024 * 1024

structure FilePin where
  bytes : Nat
  sha256 : String

structure BranchFiles where
  request : FilePin
  source : FilePin
  object : FilePin
  receipt : FilePin

structure Envelope where
  graph : FilePin
  branches : List BranchFiles
  projection : RequestProjection

private def digest? : Value → Option String
  | .string value => if digestSyntax value then some value else none
  | _ => none

private def pinFields? (fields : List (String × Value)) : Option FilePin := do
  let bytes ← field? fields "bytes" >>= natural? maximumOriginalBytes
  guard (0 < bytes)
  let sha256 ← field? fields "sha256" >>= digest?
  return ⟨bytes, sha256⟩

private def filePin? (value : Value) : Option FilePin :=
  object? ["bytes", "sha256"] value >>= pinFields?

private def sciencePin? (value : Value) : Option OriginalPin := do
  let fields ← object? ["role", "bytes", "sha256"] value
  let .string role ← field? fields "role" | none
  let pin ← pinFields? fields
  return ⟨role, pin.bytes, pin.sha256⟩

private def scope? (value : Value) : Option Scope := do
  let fields ← object? ["candidate", "protocol", "law", "target", "environment", "trust_snapshot"] value
  let pin key := field? fields key >>= digest?
  return ⟨← pin "candidate", ← pin "protocol", ← pin "law", ← pin "target",
    ← pin "environment", ← pin "trust_snapshot"⟩

private def certificate? (value : Value) : Option Ref := do
  let fields ← object? ["digest", "kind", "schema_version"] value
  let digest ← field? fields "digest" >>= digest?
  literal? "certificate" (← field? fields "kind")
  literal? "0.2" (← field? fields "schema_version")
  return ⟨digest, "certificate", "0.2"⟩

private def root? (value : Value) : Option RootSelector := do
  let fields ← object? ["index", "expected"] value
  return ⟨← field? fields "index" >>= natural? 1023, ← field? fields "expected" >>= certificate?⟩

private def theoremPart (part : String) : Bool :=
  match part.toList with
  | [] => false
  | head :: tail =>
    (letter head || head == '_') && tail.all (fun c => letter c || digit c || c == '_' || c == '\'')

private def upstream? (value : Value) : Option (String × String) := do
  let fields ← object? ["branch", "receipt_sha256"] value
  let .string branch ← field? fields "branch" | none
  return (branch, ← field? fields "receipt_sha256" >>= digest?)

private def branch? (branch : Branch) (receipts : List (String × String)) (value : Value) :
    Option (BranchSelection × BranchFiles) := do
  let fields ← object? ["branch", "goal", "upstream", "request", "proof_source", "proof_object", "receipt"] value
  literal? branch.name (← field? fields "branch")
  let pin key := field? fields key >>= filePin?
  let request ← pin "request"
  let source ← pin "proof_source"
  let object ← pin "proof_object"
  let receipt ← pin "receipt"
  let goal ← field? fields "goal" >>= object? ["root", "profile", "theorem_name"]
  let root ← field? goal "root" >>= certificate?
  let .string profile ← field? goal "profile" | none
  let .string theoremName ← field? goal "theorem_name" | none
  guard (identifier profile && theoremName.length ≤ 256 && (theoremName.splitOn ".").all theoremPart)
  let upstream ← field? fields "upstream" >>= array? upstream?
  let expected ← branch.predecessors.mapM fun parent => do
    return (parent.name, ← receipts.lookup parent.name)
  guard (upstream = expected)
  return (⟨branch, ⟨request.sha256, root, profile, theoremName⟩,
    source.sha256, object.sha256, receipt.sha256⟩, ⟨request, source, object, receipt⟩)

private def branches? (root : Ref) (value : Value) : Option (List (BranchSelection × BranchFiles)) := do
  let .array rows := value | none
  guard (rows.length = Branch.roster.length)
  let (_, _, result) ← (Branch.roster.zip rows).foldlM (fun (roots, receipts, kept) (branch, row) => do
    let entry ← branch? branch receipts row
    let selected := entry.1
    guard (selected.goal.root.digest ∉ roots && !(receipts.any fun receipt => receipt.2 == selected.receipt))
    return (selected.goal.root.digest :: roots, (branch.name, selected.receipt) :: receipts, entry :: kept))
    ([root.digest], [], [])
  return result.reverse

private def sciencePrefix : List String := [
  "forward.source", "forward.publication", "inverse.protocol", "inverse.alignment", "inverse.numerical",
  "inverse.request", "inverse.registration", "inverse.affine", "inverse.baseTrajectory", "inverse.basePublication",
  "inverse.chronology", "inverse.readouts", "inverse.publication", "inverse.observationContext", "inverse.fossils",
  "identification", "statistics.execution", "statistics.procedure", "statistics.publication",
  "statistics.witnessedCampaign", "statistics.wordRequest", "statistics.wordTranscript", "statistics.outcomes"]

private def history? (history : Nat) (roles : List String) : Option (List String) := do
  let base := s!"inverse.history.{history}"
  let trajectory :: remaining := roles | none
  guard (trajectory = base ++ ".trajectory")
  let cellPrefix := base ++ ".cell."
  let cells := remaining.takeWhile (fun role => role.startsWith cellPrefix)
  guard (!cells.isEmpty && cells == (List.range cells.length).map (fun cell => s!"{cellPrefix}{cell}"))
  return remaining.drop cells.length

private def inputs? (protocol : String) (value : Value) : Option (List OriginalPin) := do
  let inputs ← array? sciencePin? value
  let roles := inputs.map OriginalPin.role
  guard (roles.take sciencePrefix.length = sciencePrefix)
  let remaining ← history? 0 (roles.drop sciencePrefix.length) >>= history? 1
  guard remaining.isEmpty
  let pins := inputs.map fun pin => (pin.role, pin.sha256)
  guard (pins.lookup "inverse.protocol" == some protocol && pins.lookup "statistics.execution" == some protocol)
  return inputs

/-- Interpret the independently selected SciCert request without dropping its file lengths. -/
def decodeEnvelope (value : Value) : Option Envelope := do
  let fields ← object? ["format", "scope", "graph", "root", "branches", "inputs", "minimum_coverage"] value
  literal? format (← field? fields "format")
  let scope ← field? fields "scope" >>= scope?
  let graph ← field? fields "graph" >>= filePin?
  let root ← field? fields "root" >>= root?
  let branches ← field? fields "branches" >>= branches? root.expected
  let inputs ← field? fields "inputs" >>= inputs? scope.protocol
  let minimum ← field? fields "minimum_coverage" >>= rational? 4096
  guard (0 < minimum ∧ minimum ≤ 1)
  return ⟨graph, branches.map Prod.snd, ⟨scope, graph.sha256, root, branches.map Prod.fst, inputs, minimum⟩⟩

/-- Projection consumed by the original-request binder. -/
def interpret (value : Value) : Option RequestProjection :=
  (decodeEnvelope value).map Envelope.projection

/-- Read the bounded original request and verify all byte lengths before binding the proof graph. -/
def bindSelectedRequest (hash : Hasher) (selected : Selection) (originals : Originals)
    (limits : Limits) (inventory : InventoryWitness) (handoffs : List Handoff) (protocol : String)
    (inputs : Inputs) : Option (Requested interpret hash selected originals limits inventory handoffs protocol inputs) := do
  let envelope ← decodeBytes decodeEnvelope originals.rootRequest requestLimits
  guard (envelope.graph.bytes = originals.graph.length)
  for (branch, pins) in Branch.roster.zip envelope.branches do
    let original := originals.branches branch
    guard (pins.request.bytes = original.request.length ∧ pins.source.bytes = original.source.length ∧
      pins.object.bytes = original.object.length ∧ pins.receipt.bytes = original.receipt.length)
  GeoLean.Proof.ControlledStudyCoupledRoot.bindRequest interpret hash selected originals limits inventory handoffs
    protocol inputs

theorem original_document {raw limits result} (accepted : decodeBytes interpret raw limits = some result) :
    ∃ value, Grammar.ByteDocument raw value ∧ Grammar.Admissible limits raw value ∧
      interpret value = some result := decodeBytes_sound accepted

#print axioms original_document

end GeoLean.Proof.ControlledStudyRootWire

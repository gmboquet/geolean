import GeoLean.Proof.ControlledStudyOriginals
import GeoLean.Proof.ControlledStudyCoupledRoot
import GeoLean.Wire.Fields

namespace GeoLean.ControlledStudyFixture

open GeoLean.Wire GeoLean.Wire.Graph GeoLean.Wire.Fields
open GeoLean.Proof.ControlledStudy

set_option maxRecDepth 80000
set_option maxHeartbeats 80000000

private def slot : Branch → Nat
  | .solver => 1
  | .dynamics => 2
  | .chronology => 3
  | .fossil => 4
  | .forward => 5
  | .inverse => 6
  | .identification => 7
  | .coverage => 8

private def digest (padding : Char) (number : Nat) : String :=
  "sha256:" ++ String.mk (List.replicate 63 padding) ++ toString number

private def root (number : Nat) : Ref := ⟨digest 'a' number, "certificate", "0.2"⟩

private def scope : Scope :=
  ⟨digest 'b' 1, digest 'b' 2, digest 'b' 3, digest 'b' 4, digest 'b' 5, digest 'b' 6⟩

private def selected : Selection where
  scope := scope
  composedRoot := ⟨0, root 9⟩
  goal := fun branch => ⟨digest 'c' (slot branch), root (slot branch), "structural-fixture/v1", branch.name⟩

private def receipt (branch : Branch) : String := digest 'd' (slot branch)

private def handoffs : List Handoff := Branch.roster.map fun branch =>
  ⟨branch, scope, selected.goal branch, receipt branch,
    branch.predecessors.map fun parent => (parent, receipt parent)⟩

private def node (reference : Ref) (parents : List Ref) : Entry :=
  ⟨reference.digest, ⟨reference.kind, reference.version, .object [("dependencies", .array (parents.map refValue))]⟩⟩

private def roots : List Ref := Branch.roster.map fun branch => (selected.goal branch).root

private def graph (omitFossilEdge : Bool := false) : Packet :=
  let entries := Branch.roster.map fun branch =>
    let parents := if omitFossilEdge && decide (branch = .inverse) then [.dynamics] else branch.predecessors
    node (selected.goal branch).root (parents.map fun parent => (selected.goal parent).root)
  ⟨node (root 9) roots :: entries, [root 9], []⟩

private def inventory : InventoryWitness :=
  ⟨((root 9).digest, 0, []) :: roots.map fun reference => (reference.digest, 0, [reference.digest])⟩

private def view (packet : Packet) : RootView :=
  ⟨packet, selected.composedRoot, roots ++ [root 9], packet.objects, hashRequests packet.objects⟩

private def originalBytes (packet : Packet) : List UInt8 :=
  (Canonical.canonicalEncode (packetValue packet)).toOption.getD []

theorem complete_roster : (bind selected (view (graph false)) handoffs).isSome = true := by decide +kernel

theorem absent_branch_refused : (bind selected (view (graph false)) handoffs.tail).isNone = true := by decide +kernel

private def differentCandidate : List Handoff := handoffs.map fun row =>
  if row.branch = .coverage then {row with scope.candidate := digest 'b' 8} else row

theorem different_candidate_refused :
    (bind selected (view (graph false)) differentCandidate).isNone = true := by decide +kernel

private def wrongReceipt : List Handoff := handoffs.map fun row =>
  if row.branch = .inverse then
    {row with upstream := [(.dynamics, receipt .dynamics), (.fossil, receipt .chronology)]}
  else row

theorem changed_receipt_refused : (bind selected (view (graph false)) wrongReceipt).isNone = true := by decide +kernel

theorem missing_actual_edge_refused : (bind selected (view (graph true)) handoffs).isNone = true := by decide +kernel

-- Exercise the generated-root path on original canonical packet bytes.
#guard (replay (originalBytes (graph false)) {} selected inventory handoffs).isSome
#guard (replay (originalBytes (graph true)) {} selected inventory handoffs).isNone

private def archivedGraph : String := include_str "../../fixtures/controlled_study_graph/archived-native-graph.json"
private def archivedBytes : List UInt8 := archivedGraph.toUTF8.data.toList

private def string? : Value → Option String
  | .string text => some text
  | _ => none

private def archiveNodes (document : Value) : Option (List (String × String × String)) := do
  let fields ← object? ["format", "graph_id", "scope", "authority", "study_sampling", "required_stages",
    "stage_records", "nodes"] document
  literal? "scicert-e2e-native-graph/0.2" (← field? fields "format")
  array? (fun node => do
    let .object entry := node | none
    literal? "native-source/v1" (← field? entry "evidence_kind")
    let .bool false ← field? entry "selected" | none
    let .array [] ← field? entry "dependencies" | none
    return (← field? entry "stage" >>= string?, ← field? entry "target" >>= string?,
      ← field? entry "profile" >>= string?)) (← field? fields "nodes")

theorem archived_graph_marginals : decodeBytes archiveNodes archivedBytes {} = some
    [("statistical_coverage", "diffusion_qoi", "bounded-iid/v1"),
     ("statistical_coverage", "reservoir_slow", "bounded-iid/v1"),
     ("statistical_coverage", "reservoir_fast", "bounded-iid/v1"),
     ("statistical_coverage", "history_posterior_probability", "bounded-iid/v1")] := by decide +kernel

theorem archived_graph_refused : (replay archivedBytes {} selected inventory handoffs).isNone = true := by decide +kernel

namespace OriginalProofFiles

open GeoLean.Proof.ControlledStudyOriginals (ProofPins BranchFiles Originals)

private def otherRoot : Ref := ⟨digest 'e' 1, "certificate", "0.2"⟩

private def fullPacket (changeOutside : Bool) : Packet :=
  let base := graph false
  let outside : Entry := ⟨otherRoot.digest, ⟨otherRoot.kind, otherRoot.version,
    .object [("dependencies", .array []), ("outside_control", .bool changeOutside)]⟩⟩
  { base with objects := base.objects ++ [outside], roots := base.roots ++ [otherRoot] }

private def fullInventory : InventoryWitness :=
  ⟨inventory.paths ++ [(otherRoot.digest, 1, [])]⟩

private def graphOriginal := originalBytes (fullPacket false)
private def graphChanged := originalBytes (fullPacket true)

private def branchFiles (branch : Branch) : BranchFiles :=
  let role := UInt8.ofNat (slot branch)
  ⟨[1, role], [2, role], [3, role], [4, role]⟩

private def proofPins (branch : Branch) : ProofPins := ⟨digest '1' (slot branch), digest '2' (slot branch)⟩

private def bundle : Originals := ⟨graphOriginal, [5, 0], branchFiles⟩

private def chosen : GeoLean.Proof.ControlledStudyOriginals.Selection :=
  ⟨selected, digest '3' 1, digest '4' 1, proofPins⟩

private def branchRequests : List HashRequest :=
  Branch.roster.flatMap (fun branch => [⟨(selected.goal branch).originalRequest, (branchFiles branch).request⟩,
    ⟨(proofPins branch).source, (branchFiles branch).source⟩, ⟨(proofPins branch).object, (branchFiles branch).object⟩,
    ⟨receipt branch, (branchFiles branch).receipt⟩])

private def knownOriginals : List HashRequest :=
  [⟨chosen.graph, graphOriginal⟩, ⟨digest '3' 2, graphChanged⟩,
    ⟨chosen.rootRequest, bundle.rootRequest⟩] ++ branchRequests ++ hashRequests (fullPacket false).objects

private def measured (requests : List HashRequest) (bytes : List UInt8) : String :=
  ((requests.find? (fun row => row.preimage == bytes)).map HashRequest.declaredDigest).getD "unknown"

-- This table models a verifier's measured preimages for a fixed test packet.
private def fixtureHash := measured knownOriginals

private def check (selection : GeoLean.Proof.ControlledStudyOriginals.Selection) (files : Originals) :=
  GeoLean.Proof.ControlledStudyOriginals.replay fixtureHash selection files {} fullInventory handoffs

private def replaceCoverage (change : BranchFiles → BranchFiles) : Originals :=
  { bundle with branches := fun branch =>
      if branch = .coverage then change (branchFiles branch) else branchFiles branch }

private def differentRequest := replaceCoverage fun files => {files with request := (branchFiles .inverse).request}
private def differentSource := replaceCoverage fun files => {files with source := (branchFiles .inverse).source}
private def differentObject := replaceCoverage fun files => {files with object := (branchFiles .inverse).object}
private def differentReceipt := replaceCoverage fun files => {files with receipt := (branchFiles .inverse).receipt}

#guard (check chosen bundle).isSome
#guard (check chosen {bundle with graph := graphChanged}).isNone
#guard (replay graphChanged {} selected fullInventory handoffs).isSome
#guard (check {chosen with graph := digest '3' 2} {bundle with graph := graphChanged}).isNone
#guard (check chosen {bundle with rootRequest := [5, 1]}).isNone
#guard (check chosen differentRequest).isNone
#guard (check chosen differentSource).isNone
#guard (check chosen differentObject).isNone
#guard (check chosen differentReceipt).isNone

private def study : Replayed := ⟨view (graph false), fun branch =>
  ⟨branch, scope, selected.goal branch, receipt branch, branch.predecessors.map fun parent => (parent, receipt parent)⟩⟩

private abbrev pinnedFiles := GeoLean.Proof.ControlledStudyOriginals.BranchBound (measured branchRequests) chosen

theorem branch_roster_bound : ∀ branch, pinnedFiles bundle study branch := by decide +kernel

theorem foreign_files_refused :
    ¬ pinnedFiles differentRequest study .coverage ∧ ¬ pinnedFiles differentSource study .coverage ∧
    ¬ pinnedFiles differentObject study .coverage ∧ ¬ pinnedFiles differentReceipt study .coverage := by decide +kernel

#print axioms branch_roster_bound
#print axioms foreign_files_refused

namespace CoupledRoot

open GeoLean.Proof.ControlledStudyCoupledRoot (Inputs RequestProjection bindRequest selectedBranches)
open GeoLean.Dynamics.SharedAgeFitPublication (OriginalDocuments HistoryDocuments)

private def common : List UInt8 := [9, 0]
private def firstCell : List UInt8 := [9, 1]
private def secondCell : List UInt8 := [9, 2]

private def first : HistoryDocuments := ⟨common, [firstCell, secondCell]⟩
private def second : HistoryDocuments := ⟨common, [secondCell, firstCell]⟩

private def inverse : OriginalDocuments := {
  protocol := common
  alignment := common
  numerical := common
  request := common
  registration := common
  affine := common
  baseTrajectory := common
  basePublication := common
  chronology := common
  readouts := common
  inverse := common
  histories := [first, second]
}

private def science : Inputs :=
  ⟨⟨common, common⟩, ⟨inverse, common, common⟩, ⟨⟨common, common, common, common⟩, common, common, common⟩,
    common⟩

private def requestBytes (variant : String) : List UInt8 :=
  (Canonical.canonicalEncode (.string variant)).toOption.getD []

private def variants := ["selected", "foreign-graph", "foreign-root", "foreign-proof", "impossible-coverage"]

private def hash : List UInt8 → String :=
  measured (knownOriginals ++
    [⟨digest '8' 0, common⟩, ⟨digest '8' 1, firstCell⟩, ⟨digest '8' 2, secondCell⟩] ++
    variants.zipIdx.map (fun (variant, index) => ⟨digest '7' index, requestBytes variant⟩))

private def declaration : RequestProjection :=
  ⟨scope, chosen.graph, selected.composedRoot, selectedBranches chosen study, science.measure hash, 19/20⟩

-- A local interpreter for the test request bytes. The candidate interpreter
-- is supplied separately from the authorized consumer request.
private def interpret : Value → Option RequestProjection
  | .string "selected" => some declaration
  | .string "foreign-graph" => some { declaration with graph := digest '3' 2 }
  | .string "foreign-root" => some { declaration with root := ⟨1, root 9⟩ }
  | .string "foreign-proof" => some { declaration with branches := declaration.branches.map fun branch =>
      if branch.branch = .coverage then { branch with object := digest '2' (slot .inverse) } else branch }
  | .string "impossible-coverage" => some { declaration with minimumCoverage := 21/20 }
  | _ => none

private def checkRequest (pinned : String) (request : List UInt8) (protocol : String) (data : Inputs) : Bool :=
  (bindRequest interpret hash {chosen with rootRequest := pinned} {bundle with rootRequest := request}
    {} fullInventory handoffs protocol data).isSome

private def checkCase (variant : String) (protocol : String) (data : Inputs) : Bool :=
  checkRequest (hash (requestBytes variant)) (requestBytes variant) protocol data

private def changedTranscript : Inputs :=
  {science with statistical.witness.transcript := secondCell}

private def changedCellOrder : Inputs :=
  {science with inverse.inverse.histories := [{first with cells := first.cells.reverse}, second]}

theorem measured_root_request_accepted :
    checkCase "selected" scope.protocol science = true ∧
    declaration.branches.length = 8 ∧ declaration.inputs.length = 29 := by decide +kernel

theorem changed_word_transcript_refused :
    science.statistical.witness.transcript = [9, 0] ∧
    changedTranscript.statistical.witness.transcript = [9, 2] ∧
    checkCase "selected" scope.protocol changedTranscript = false := by decide +kernel

#print axioms measured_root_request_accepted
#print axioms changed_word_transcript_refused

#guard checkCase "selected" scope.protocol science
#guard !(checkCase "foreign-graph" scope.protocol science)
#guard !(checkCase "foreign-root" scope.protocol science)
#guard !(checkCase "foreign-proof" scope.protocol science)
#guard !(checkCase "impossible-coverage" scope.protocol science)
#guard !(checkCase "selected" (digest 'b' 9) science)
#guard !(checkCase "selected" scope.protocol changedTranscript)
#guard !(checkCase "selected" scope.protocol changedCellOrder)
#guard !(checkRequest (hash (requestBytes "selected")) (requestBytes "selected" ++ [32]) scope.protocol science)

end CoupledRoot

end OriginalProofFiles

#print axioms complete_roster
#print axioms absent_branch_refused
#print axioms different_candidate_refused
#print axioms changed_receipt_refused
#print axioms missing_actual_edge_refused
#print axioms archived_graph_marginals
#print axioms archived_graph_refused

end GeoLean.ControlledStudyFixture

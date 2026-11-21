import GeoLean.Proof.ControlledStudy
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

#print axioms complete_roster
#print axioms absent_branch_refused
#print axioms different_candidate_refused
#print axioms changed_receipt_refused
#print axioms missing_actual_edge_refused
#print axioms archived_graph_marginals
#print axioms archived_graph_refused

end GeoLean.ControlledStudyFixture

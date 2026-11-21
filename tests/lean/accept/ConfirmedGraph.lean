import GeoLean.Wire.Graph.ConfirmedRoot

namespace GeoLean.ConfirmedGraphFixture

open GeoLean.Wire GeoLean.Wire.Graph

set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

private def bytes (text : String) := text.toUTF8.data.toList
private def limits : Limits := {bytes := 65536, depth := 24, nodes := 4096}
private def space : Ref :=
  ⟨"sha256:ddf491f9216eaaed8bc746c667cca322a0bd2f0a79358c393060c181dc00759f", "space", "0.2"⟩
private def vector : Ref :=
  ⟨"sha256:5e01cb9c4f816ef28d70289dc705f57f1facd7cf7cab1aeaf4bf7e540f5ad6ad", "vector", "0.2"⟩
private def inventory : InventoryWitness := ⟨[(space.digest, 0, [space.digest]), (vector.digest, 0, [])]⟩
private def separateRoots : InventoryWitness := ⟨[(space.digest, 1, []), (vector.digest, 0, [])]⟩
private def spaceFirst : InventoryWitness := ⟨[(space.digest, 0, []), (vector.digest, 1, [])]⟩

private def spaceObject : String := include_str "../../fixtures/graph_confirmation/space-object.json"
private def vectorObject : String := include_str "../../fixtures/graph_confirmation/vector-object.json"

-- The SHA-256 reference entries were measured outside Lean. Full preimage
-- comparisons exercise the domain, canonical bytes, and declared identities.
private def digestTable : List (List UInt8 × String) :=
  let preimage := fun (text : String) => Canonical.hashPreimage (bytes text)
  [(preimage spaceObject, space.digest), (preimage vectorObject, vector.digest),
    (preimage (include_str "../../fixtures/graph_confirmation/changed-space-object.json"),
      "sha256:a18962a6f3a76d2d270f4197eb937e26340f2f8cd92ecb014df9b4b5a5eb4cd4"),
    (preimage (include_str "../../fixtures/graph_confirmation/changed-vector-object.json"),
      "sha256:8a2bed3f1d0d430bc97045667dfc0475b40488c998872566602c6c44b9f2c1fb")]

private def fixtureHash (data : List UInt8) : String :=
  ((digestTable.find? fun row => row.1 == data).map Prod.snd).getD ""

private def selected (text : String) (root : Ref) (paths : InventoryWitness) : Option (List Ref × Value) := do
  let checked ← (confirmPacketRoot fixtureHash (bytes text) limits ⟨0, root⟩ paths 16).toOption
  let entry ← checked.view.entries.getLast?
  some (checked.view.order, entry.object.payload)

private def refused (text : String) (root : Ref) (paths : InventoryWitness) : Option ConfirmedRootError :=
  match confirmPacketRoot fixtureHash (bytes text) limits ⟨0, root⟩ paths 16 with
  | .ok _ => none
  | .error cause => some cause

private def vectorPayload : Value := .object [("space", refValue space), ("values", .array [.string "1/1"])]
private def expected := some ([space, vector], vectorPayload)

theorem retained_graph :
    selected (include_str "../../fixtures/graph_confirmation/original.json") vector inventory = expected :=
  by decide +kernel

theorem retained_reverse_graph :
    selected (include_str "../../fixtures/graph_confirmation/reordered.json") vector inventory = expected :=
  by decide +kernel

theorem wrong_reference_kind_refused :
    refused (include_str "../../fixtures/graph_confirmation/wrong-reference-kind.json") {vector with kind := "space"} inventory =
      some (.graph .rootWitness) := by decide +kernel

theorem changed_object_bytes_refused :
    refused (include_str "../../fixtures/graph_confirmation/changed-object-bytes.json") vector inventory = some .hashMismatch :=
  by decide +kernel

theorem unreachable_object_refused :
    refused (include_str "../../fixtures/graph_confirmation/unreachable-object.json") space inventory = some (.graph .inventory) :=
  by decide +kernel

theorem missing_reference_refused :
    refused (include_str "../../fixtures/graph_confirmation/missing-reference.json") vector inventory = some (.graph .rootWitness) :=
  by decide +kernel

theorem duplicate_object_refused :
    refused (include_str "../../fixtures/graph_confirmation/duplicate-object.json") vector inventory = some (.graph .inventory) :=
  by decide +kernel

theorem cyclic_wire_refused :
    refused (include_str "../../fixtures/graph_confirmation/cyclic-wire-hash.json") vector separateRoots = some (.graph .rootWitness) :=
  by decide +kernel

theorem stale_unselected_object_refused :
    refused (include_str "../../fixtures/graph_confirmation/stale-unselected-object.json") space spaceFirst = some .hashMismatch :=
  by decide +kernel

private def encodePacket (packet : Packet) := Canonical.candidate (packetValue packet)
private def spaceEntry : Entry := ⟨space.digest, ⟨space.kind, space.version, .object []⟩⟩
private def cycleGraph : Packet :=
  ⟨[spaceEntry, ⟨vector.digest, ⟨vector.kind, vector.version, .object [("space", refValue vector)]⟩⟩],
    [vector, space], []⟩

theorem resolved_cycle_refused_before_hashing :
    followPath cycleGraph.objects vector [vector] = some vector ∧
      ((checkOrderedPacketRoot (encodePacket cycleGraph) limits ⟨0, vector⟩ separateRoots 16).toOption).isNone = true :=
  by decide +kernel

private def forkRoot : Ref :=
  ⟨"sha256:ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff", "statement", "0.2"⟩
private def forkGraph : Packet :=
  ⟨[spaceEntry, ⟨vector.digest, ⟨vector.kind, vector.version, .object []⟩⟩,
    ⟨forkRoot.digest, ⟨forkRoot.kind, forkRoot.version, .object [("inputs", .array [refValue space, refValue vector])]⟩⟩],
    [forkRoot], []⟩
private def forkSchedule (packet : Packet) : Option (List Ref) :=
  let paths : InventoryWitness :=
    ⟨[(space.digest, 0, [space.digest]), (vector.digest, 0, [vector.digest]), (forkRoot.digest, 0, [])]⟩
  ((checkOrderedPacketRoot (encodePacket packet) limits ⟨0, forkRoot⟩ paths 16).toOption).map RootView.order

theorem independent_siblings_have_one_schedule :
    forkSchedule forkGraph = some [vector, space, forkRoot] ∧
      forkSchedule {forkGraph with objects := forkGraph.objects.reverse} = some [vector, space, forkRoot] := by decide +kernel

#print axioms retained_graph
#print axioms retained_reverse_graph
#print axioms wrong_reference_kind_refused
#print axioms changed_object_bytes_refused
#print axioms unreachable_object_refused
#print axioms missing_reference_refused
#print axioms duplicate_object_refused
#print axioms cyclic_wire_refused
#print axioms stale_unselected_object_refused
#print axioms resolved_cycle_refused_before_hashing
#print axioms independent_siblings_have_one_schedule

end GeoLean.ConfirmedGraphFixture

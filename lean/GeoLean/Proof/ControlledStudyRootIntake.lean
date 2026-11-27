import GeoLean.Proof.ControlledStudyRootWire
import Std.Data.HashMap

/-! Derive the graph inventory needed to bind an original W48 publication. -/
namespace GeoLean.Proof.ControlledStudyRootIntake

open GeoLean.Wire GeoLean.Wire.Graph
open GeoLean.Proof.ControlledStudy (Handoff replay_sound)
open GeoLean.Proof.ControlledStudyOriginals (Hasher Selection Originals)
open GeoLean.Proof.ControlledStudyCoupledRoot (Inputs Requested)
open GeoLean.Proof.ControlledStudyRootWire (interpret bindSelectedRequest)

private abbrev Path := Nat × List String

/--
Build digest reachability paths from all declared packet roots. The first
encounter records a shortest path, with the declared root and reference order
breaking ties. The existing graph binder rechecks every derived path and the
selected root's typed dependencies.
-/
def deriveInventory (packet : Packet) : InventoryWitness := Id.run do
  let objects := packet.objects.foldl (fun (entries : Std.HashMap String Entry) entry =>
    entries.insert entry.digest entry) {}
  let mut discovered : Std.HashMap String Path := {}
  let mut frontier : List String := []
  for (root, index) in packet.roots.zipIdx do
    if objects.contains root.digest && !discovered.contains root.digest then
      discovered := discovered.insert root.digest (index, [])
      frontier := root.digest :: frontier
  frontier := frontier.reverse
  for _ in [:packet.objects.length] do
    if frontier.isEmpty then
      break
    let mut next : List String := []
    for digest in frontier do
      let some entry := objects[digest]? | continue
      let some (index, path) := discovered[digest]? | continue
      let some references := scanRefs entry.object.payload | continue
      for reference in references do
        let child := reference.digest
        if objects.contains child && !discovered.contains child then
          discovered := discovered.insert child (index, child :: path)
          next := child :: next
    frontier := next.reverse
  return ⟨packet.objects.filterMap fun entry =>
    (discovered[entry.digest]?).map fun (index, path) => (entry.digest, index, path.reverse)⟩

structure Bound (hash : Hasher) (selected : Selection) (originals : Originals) (limits : Limits)
    (handoffs : List Handoff) (protocol : String) (inputs : Inputs) where
  packet : Packet
  originalGraph : decodePacketBytes originals.graph limits = .ok packet
  binding : Requested interpret hash selected originals limits (deriveInventory packet) handoffs protocol inputs

/-- Use the packet bytes staged from the selected publication. The independent
hash, branch handoffs and science bytes enter through the existing binder. -/
def bindPreparedRequest (hash : Hasher) (selected : Selection) (originals : Originals) (limits : Limits)
    (handoffs : List Handoff) (protocol : String) (inputs : Inputs) :
    Option (Bound hash selected originals limits handoffs protocol inputs) :=
  match decoded : decodePacketBytes originals.graph limits with
  | .error _ => none
  | .ok packet => do
    let binding ← bindSelectedRequest hash selected originals limits (deriveInventory packet) handoffs protocol inputs
    return ⟨packet, decoded, binding⟩

theorem Bound.inventory_checked {hash selected originals limits handoffs protocol inputs}
    (bound : Bound hash selected originals limits handoffs protocol inputs) :
    InventoryConditions bound.packet (deriveInventory bound.packet) ∧
      ∀ entry ∈ bound.packet.objects, DeclaredReachable bound.packet entry.digest := by
  obtain ⟨actual, decoded, replayed⟩ :=
    checkGeneratedPacketRoot_sound (replay_sound bound.binding.graph.graphReplayed).1
  have same : actual = bound.packet := Except.ok.inj (decoded.symm.trans bound.originalGraph)
  have facts := checkPacketRoot_sound replayed
  have packetSame : bound.binding.graph.study.view.packet = bound.packet :=
    (Except.ok.inj (facts.2.1.symm.trans decoded)).trans same
  have checked := facts.2.2.1
  rw [packetSame] at checked
  exact ⟨(checkInventory_iff _ _).mp checked, fun _ member => inventory_no_unused checked member⟩

#print axioms Bound.inventory_checked

end GeoLean.Proof.ControlledStudyRootIntake

import GeoLean.Wire.Scientific.Roots.RuleWitnesses
import GeoLean.Wire.Scientific.Claims.PropositionMeaning
import GeoLean.Wire.Graph.GeneratedView

namespace GeoLean.Scientific.Roots
open GeoLean.Wire GeoLean.Scientific.Objects GeoLean.Scientific.Claims

structure SelectedSource (bytes : List UInt8) (limits : Limits) (selector : Graph.RootSelector)
    (inventory : Graph.InventoryWitness) (depth : Nat) where
  view : Graph.RootView
  checked : Graph.checkGeneratedPacketRoot bytes limits selector inventory depth = .ok view

theorem selectedSource_facts {bytes limits selector inventory depth}
    (source : SelectedSource bytes limits selector inventory depth) :
    Graph.decodePacketBytes bytes limits = .ok source.view.packet ∧
    Graph.InventoryConditions source.view.packet inventory ∧
    Graph.AdmissibleRoot source.view.packet selector depth := by
  obtain ⟨packet,original,checked⟩ := Graph.checkGeneratedPacketRoot_sound source.checked
  have facts := Graph.checkPacketRoot_sound checked
  exact ⟨facts.2.1,(Graph.checkInventory_iff _ _).mp facts.2.2.1,
    Graph.checked_root_admissible facts.2.2.2.1⟩

def SelectedSource.unique {bytes limits selector inventory depth}
    (source : SelectedSource bytes limits selector inventory depth) : Graph.UniqueEntries source.view.packet.objects :=
  (selectedSource_facts source).2.1.2.1

/-- Use an already established byte-decoder equality. The graph inventory
    and generated root witness are still checked against that exact packet. -/
def SelectedSource.fromDecoded {bytes limits} (packet : Graph.Packet)
    (decoded : Graph.decodePacketBytes bytes limits = .ok packet)
    (selector : Graph.RootSelector) (inventory : Graph.InventoryWitness) (depth : Nat) :
    Except Graph.GraphError (SelectedSource bytes limits selector inventory depth) :=
  let witness := fun () => Graph.generateRootWitnessFast packet.objects selector.expected
  match verified : Graph.checkDecodedPacketRoot packet selector inventory witness depth with
  | .error cause => .error cause
  | .ok view => .ok ⟨view, by
      rw [Graph.checkGeneratedPacketRoot_eq decoded]
      simpa only [Graph.checkPacketRoot, decoded] using verified⟩

/- Syntax/type integration of the EXACT requested certificate root. It is not
   proof-DAG verification or a published scientific receipt. The next stage must
   construct the mathematical derivation and its exact assumption closure. -/
structure SelectedCertificateSyntax (bytes : List UInt8) (limits : Limits) (selector : Graph.RootSelector)
    (inventory : Graph.InventoryWitness) (depth : Nat) where
  source : SelectedSource bytes limits selector inventory depth
  reference : TypedRef "certificate"
  requested : reference.raw = selector.expected
  header : BoundObject source.view.packet.objects "certificate" certificateHeaderCodec reference
  witness : RuleWitness
  witnessSource : header.payload.value.witness = witnessValue witness
  witnessValid : WitnessValid witness
  rule : witnessRule witness = header.payload.value.rule
  conclusion : TypedStatement source.view.packet.objects header.payload.value.conclusion

def readSelectedCertificateFromSource {bytes limits selector inventory depth}
    (source : SelectedSource bytes limits selector inventory depth) (fuel : Nat) :
    Option (SelectedCertificateSyntax bytes limits selector inventory depth) := do
  if valid : Graph.RefValid selector.expected then
    if kind : selector.expected.kind = "certificate" then
      let reference : TypedRef "certificate" := ⟨selector.expected,valid,kind⟩
      let header ← resolveObject source.view.packet.objects "certificate" certificateHeaderCodec reference
      match decoded : decodeWitness header.payload.value.rule header.payload.value.witness with
      | none => none
      | some witness => do
        let conclusion ← elaborateStatement fuel source.view.packet.objects header.payload.value.conclusion
        let facts := decodeWitness_source decoded
        some ⟨source,reference,rfl,header,witness,facts.1,facts.2.1,facts.2.2,conclusion⟩
    else none
  else none

def readSelectedCertificate (bytes : List UInt8) (limits : Limits) (selector : Graph.RootSelector)
    (inventory : Graph.InventoryWitness) (depth fuel : Nat) :
    Option (SelectedCertificateSyntax bytes limits selector inventory depth) :=
  match checked : Graph.checkGeneratedPacketRoot bytes limits selector inventory depth with
  | .error _ => none
  | .ok view => readSelectedCertificateFromSource ⟨view, checked⟩ fuel

theorem selectedCertificate_original_root {bytes limits selector inventory depth}
    (root : SelectedCertificateSyntax bytes limits selector inventory depth) :
    Graph.decodePacketBytes bytes limits = .ok root.source.view.packet ∧
    root.source.view.packet.roots[selector.index]? = some root.reference.raw ∧
    Graph.AdmissibleRoot root.source.view.packet selector depth ∧
    root.header.entry.object.payload = certificateValue root.header.payload.value ∧
    root.header.payload.value.witness = witnessValue root.witness ∧
    root.conclusion.source.entry.object.payload = statementValue root.conclusion.source.data := by
  obtain ⟨original,_,graph⟩ := selectedSource_facts root.source
  have selected := (Graph.selectRoot_iff.mp graph.selected).1
  rw [← root.requested] at selected
  exact ⟨original,selected,graph,root.header.payload.source,root.witnessSource,root.conclusion.source.source⟩

#print axioms selectedSource_facts
#print axioms SelectedSource.unique
#print axioms selectedCertificate_original_root
end GeoLean.Scientific.Roots

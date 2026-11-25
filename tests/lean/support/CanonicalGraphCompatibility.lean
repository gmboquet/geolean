import GeoLean.Wire.CanonicalSource
import GeoLean.Wire.Graph.ConfirmedRoot

namespace GeoLean.ConfirmedGraphHandoff

open GeoLean.Wire GeoLean.Wire.Canonical GeoLean.Wire.Graph

/-- The confirmed packet and the canonical source witness use the same original document. -/
theorem canonical_source_packet {hash input limits selector inventory depth}
    (source : CheckedSource input limits)
    (root : ConfirmedRoot hash input limits selector inventory depth) :
    Grammar.ByteDocument input source.value ∧ Grammar.Admissible limits input source.value ∧
      normalize source.value = packetValue root.view.packet ∧
      ObjectsHashBound hash root.view.packet.objects := by
  obtain ⟨_, decoded, normalized, _, _⟩ := decodePacketBytes_sound root.source.1
  have same := Except.ok.inj (source.parsed.symm.trans decoded)
  refine ⟨source.sound.1, source.sound.2.1, ?_, root.objectHashes⟩
  simpa only [same] using normalized

#print axioms canonical_source_packet

end GeoLean.ConfirmedGraphHandoff

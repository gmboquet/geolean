import GeoLean.General.TemporalTargetSource

/-! The original temporal conversion transports the whole real coordinate support. -/
namespace GeoLean.General.TemporalTargetSource

open GeoLean.Wire.Fields

/-- The two axis roles and their exact real coordinate image follow from the
same accepted conversion packet. -/
theorem decodeBytes_coordinateSupport_exact {bytes limits packet}
    (accepted : decodeBytes decodeValidPacket bytes limits = some packet) :
    ∃ sourceAxis, packet.target.axis = some sourceAxis ∧
      packet.converted.axis = some packet.destination ∧
      sourceAxis.convertReal packet.destination '' packet.target.support.realSupport =
        packet.converted.support.realSupport := by
  obtain ⟨sourceAxis, source, destination⟩ := (decodeBytes_valid accepted).exact_axes
  refine ⟨sourceAxis, source, destination, ?_⟩
  have canonical : sourceAxis.toCanonicalReal '' packet.target.support.realSupport =
      packet.destination.toCanonicalReal '' packet.converted.support.realSupport := by
    simpa only [Target.realSupport, source, destination] using (decodeBytes_realSupport_exact accepted).1
  have injective : Function.Injective packet.destination.toCanonicalReal :=
    Function.LeftInverse.injective packet.destination.from_toCanonicalReal
  apply (Set.image_injective.mpr injective)
  rw [Set.image_image]
  change (packet.destination.toCanonicalReal ∘ sourceAxis.convertReal packet.destination) ''
      packet.target.support.realSupport = packet.destination.toCanonicalReal '' packet.converted.support.realSupport
  rw [sourceAxis.canonical_convertReal]
  exact canonical

#print axioms decodeBytes_coordinateSupport_exact

end GeoLean.General.TemporalTargetSource

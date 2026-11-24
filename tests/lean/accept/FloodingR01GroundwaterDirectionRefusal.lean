import GeoLean.Flooding.R01.GroundwaterDirections

namespace GeoLean.Flooding.R01.GroundwaterDirections.RefusalFixture

private def selection : Entry :=
  ⟨⟨⟨"simulation-registration", 32⟩, "river-aquifer", "aquifer", "floodplain", (0, 3600)⟩,
    ⟨(4, 6), (1, 2)⟩⟩

private def changedLedger : Entry :=
  { selection with gross := { selection.gross with outOfReceiver := (2, 3) } }

private def refused : Bool :=
  match check selection changedLedger with
  | .error .grossMismatch => true
  | _ => false

#guard refused

end GeoLean.Flooding.R01.GroundwaterDirections.RefusalFixture

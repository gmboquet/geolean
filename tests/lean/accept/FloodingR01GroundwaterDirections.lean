import GeoLean.Flooding.R01.GroundwaterDirections

namespace GeoLean.Flooding.R01.GroundwaterDirections.Fixture

private def selection : Entry :=
  ⟨⟨⟨"simulation-registration", 32⟩, "river-aquifer", "aquifer", "floodplain", (0, 3600)⟩,
    ⟨(4, 6), (1, 2)⟩⟩

private def accepted : Bool :=
  match check selection selection with
  | .ok _ => true
  | .error _ => false

#guard accepted
#guard decide (selection.gross.receiver = (2, 5))
#guard decide (selection.gross.donor = (-5, -2))

end GeoLean.Flooding.R01.GroundwaterDirections.Fixture

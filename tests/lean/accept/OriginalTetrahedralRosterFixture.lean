import GeoLean.FEM.SourceWire

namespace GeoLean.OriginalTetrahedralRosterFixture

open GeoLean.FEM.Source GeoLean.FEM.Source.Wire GeoLean.Wire

def packet : List UInt8 :=
  (include_str "../../fixtures/fem_simplex/two-tetrahedra-packet.json").toUTF8.data.toList

def request : List UInt8 :=
  (include_str "../../fixtures/fem_simplex/two-tetrahedra-claim.json").toUTF8.data.toList

def limits : Limits := {bytes := 4096}

def observation : Option (List ℚ × List ℚ × ℚ × ℚ × ℚ) := do
  let ⟨selected, checked⟩ ← (replay packet request limits 4096 2).toOption
  let squared := checked.data.witness.residualSquared selected.model 2
  return (List.ofFn selected.model.load, List.ofFn (fun cell => selected.model.vertices 2 cell 1 0),
    squared, selected.model.diffusion⁻¹ * squared, selected.radius)

#guard observation == some ([3, 6], [1, 3], 1 / 4, 1 / 8, 1 / 2)

end GeoLean.OriginalTetrahedralRosterFixture

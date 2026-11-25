import GeoLean.FEM.SourceWire

namespace GeoLean.OriginalWeakTriangleFixture

open GeoLean.FEM.Source GeoLean.FEM.Source.Wire GeoLean.Wire

def packet : List UInt8 :=
  (include_str "../../fixtures/original_weak_fem/packet.json").toUTF8.data.toList

def request : List UInt8 :=
  (include_str "../../fixtures/original_weak_fem/request.json").toUTF8.data.toList

def limits : Limits := {bytes := 4096}

def observation : Option (ℚ × ℚ × ℚ) := do
  let ⟨selected, checked⟩ ← (replay packet request limits 4096 1).toOption
  let squared := checked.data.witness.residualSquared selected.model 1
  return (squared, selected.model.diffusion⁻¹ * squared, selected.radius)

#guard observation == some (3 / 8, 3 / 16, 1 / 2)

end GeoLean.OriginalWeakTriangleFixture

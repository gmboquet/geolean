import GeoLean.FEM.SourceIntegral
import GeoLean.FEM.SourceFamilyWire

namespace GeoLean.FEM.Source.Integral.Wire
open GeoLean.Wire GeoLean.Wire.Fields

def claim? (bits d : Nat) (value : Value) : Option Claim := do
  let f ← object? ["format","family","density","output_radius"] value
  literal? "scicert-fem-integral-claim/0.1" (← field? f "format")
  let family ← Family.Wire.claim? bits d (← field? f "family")
  let density ← array? (rational? bits) (← field? f "density")
  let radius ← rational? bits (← field? f "output_radius")
  if density.length=family.model.cells.length then some ⟨family,density,radius⟩ else none

def witness? (bits : Nat) (value : Value) : Option Witness := do
  let f ← object? ["lower","upper","slope"] value
  some ⟨← rational? bits (← field? f "lower"),← rational? bits (← field? f "upper"),
    ← rational? bits (← field? f "slope")⟩

end GeoLean.FEM.Source.Integral.Wire

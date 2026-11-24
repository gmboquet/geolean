import GeoLean.Oil.R02.FractureTransmission

/-! Two synthetic anisotropic matrix half-cells share a normal fracture face.
The oblique unit normal gives different contracted permeabilities. -/
namespace GeoLean.OilR02FractureFixture

open GeoLean.Oil.R02.FractureTransmission

def original : Face :=
  ⟨"synthetic-mesh", "edge-7", "fracture-1", ⟨3 / 5, 4 / 5⟩, 2,
   ⟨"matrix-left", "facies-left", 108 / 25, ⟨4, 1, 1, 3⟩⟩,
   ⟨"matrix-right", "facies-right", 14 / 5, ⟨3, -1, -1, 2⟩⟩,
   1 / 2, 1 / 4⟩

def pressure : Pressure := ⟨18, 8⟩
def report : Report := ⟨4, -4, 16, 12⟩

theorem exact_normal_contractions :
    normalPermeability original.left.tensor original.normal = 108 / 25 ∧
      normalPermeability original.right.tensor original.normal = 7 / 5 ∧
      original.resistance = 5 := by decide +kernel

theorem exact_pressure_and_opposing_rates :
    accepts original original pressure report = true := by decide +kernel

theorem exact_pressure_work :
    (pressure.left - pressure.right) * report.leftOutflow = 40 ∧
      original.area * original.resistance * (original.density pressure) ^ 2 = 40 := by decide +kernel

#print axioms exact_normal_contractions
#print axioms exact_pressure_and_opposing_rates
#print axioms exact_pressure_work

end GeoLean.OilR02FractureFixture

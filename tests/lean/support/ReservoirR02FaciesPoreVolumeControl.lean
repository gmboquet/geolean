import ReservoirR02FaciesPoreVolume

namespace GeoLean.ReservoirR02FaciesControl

open GeoLean.ReservoirFormation.R02.FaciesPoreVolume GeoLean.ReservoirR02FaciesFixture

def foreignLaw : Selection :=
  { selection with carbonate :=
      { selection.carbonate with law :=
          { selection.carbonate.law with material := selection.clastic.geometry.material } } }

theorem material_relabeling_preserves_pore_volume_arithmetic :
    calculate foreignLaw = independentlyExpected := by decide +kernel

theorem foreign_material_is_refused_on_the_same_geometry :
    accepts selection foreignLaw independentlyExpected = false ∧
    accepts foreignLaw foreignLaw independentlyExpected = false := by
  decide +kernel

#print axioms material_relabeling_preserves_pore_volume_arithmetic
#print axioms foreign_material_is_refused_on_the_same_geometry

end GeoLean.ReservoirR02FaciesControl

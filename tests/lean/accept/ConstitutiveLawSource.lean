import GeoLean.General.ScientificTypes

namespace GeoLean.ConstitutiveLawSourceFixture
open GeoLean.General

private def source : SourceIndex := ⟨"constitutive-law", 0⟩

private def scalar (name : String) (unit : GeoLean.Dimension) : VectorType :=
  ⟨⟨name, 0⟩, 1, unit, "frame", "domain", by decide⟩

private def material (unit : GeoLean.Dimension) : TensorType :=
  ⟨⟨"material", 0⟩, 1, 1, unit, "frame", "frame", "domain", "domain", by decide, by decide⟩

private def temperature := scalar "temperature" {temperature := 1}
private def gradient := scalar "temperature-gradient" {length := -1, temperature := 1}
private def conduction := material {length := 1, mass := 1, time := -3, temperature := -1}
private def heatFlux := scalar "heat-flux" {mass := 1, time := -3}

private def head := scalar "head" GeoLean.length
private def headGradient := scalar "head-gradient" {}
private def conductivity := material GeoLean.velocity
private def discharge := scalar "discharge" GeoLean.velocity

theorem exact_fourier_admitted :
    (ConstitutiveLaw.check source .fourierConduction temperature gradient conduction heatFlux).isSome =
      true := by
  decide +kernel

theorem exact_darcy_admitted :
    (ConstitutiveLaw.check source .darcyFlow head headGradient conductivity discharge).isSome =
      true := by
  decide +kernel

theorem exact_fourier_flux_type :
    ∃ output, conduction.contract? gradient = some output ∧ output.length = heatFlux.length ∧
      output.unit = heatFlux.unit ∧ output.frame = heatFlux.frame ∧ output.domain = heatFlux.domain := by
  have present := exact_fourier_admitted
  cases accepted :
      ConstitutiveLaw.check source .fourierConduction temperature gradient conduction heatFlux with
  | none => simp [accepted] at present
  | some law => exact ConstitutiveLaw.checked_flux_type accepted

theorem changed_material_frame_refused :
    (ConstitutiveLaw.check source .fourierConduction temperature gradient
      {conduction with columnFrame := "changed"} heatFlux).isNone = true := by
  decide +kernel

theorem changed_material_dimension_refused :
    (ConstitutiveLaw.check source .darcyFlow head headGradient
      {conductivity with unit := GeoLean.length} discharge).isNone = true := by
  decide +kernel

#print axioms exact_fourier_admitted
#print axioms exact_darcy_admitted
#print axioms exact_fourier_flux_type
#print axioms changed_material_frame_refused
#print axioms changed_material_dimension_refused

end GeoLean.ConstitutiveLawSourceFixture

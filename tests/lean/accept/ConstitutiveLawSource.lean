import GeoLean.General.SourceCorrespondence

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

private def fourierLaw : ConstitutiveLaw :=
  (ConstitutiveLaw.check source .fourierConduction temperature gradient conduction heatFlux).get
    exact_fourier_admitted

private def domain : Domain := ⟨⟨"domain", 0⟩, ⟨⟨"frame", 0⟩, "reference", 2⟩, "domain", .none⟩
private def stateSpace : FunctionSpace := ⟨⟨"state-space", 0⟩, domain, temperature, .sobolevH1, rfl⟩
private def fluxSpace : FunctionSpace := ⟨⟨"flux-space", 0⟩, domain, heatFlux, .hDiv, rfl⟩
private def heatSource := scalar "heat-source" {length := -1, mass := 1, time := -3}
private def heatResidual := scalar "heat-residual" {length := -1, mass := 1, time := -3}

theorem exact_fourier_conservation_admitted :
    (SteadyConservation.check source stateSpace fluxSpace fourierLaw heatSource heatResidual).map
        (fun process => (process.sourceIndex, process.stateSpace, process.fluxSpace, process.source,
          process.residual)) = some (source, stateSpace, fluxSpace, heatSource, heatResidual) := by
  decide +kernel

theorem changed_flux_regularity_refused :
    (SteadyConservation.check source stateSpace {fluxSpace with regularity := .continuous}
      fourierLaw heatSource heatResidual).isNone = true := by
  decide +kernel

theorem changed_residual_unit_refused :
    (SteadyConservation.check source stateSpace fluxSpace fourierLaw heatSource
      {heatResidual with unit := GeoLean.length}).isNone = true := by
  decide +kernel

private def darcyLaw : ConstitutiveLaw :=
  (ConstitutiveLaw.check source .darcyFlow head headGradient conductivity discharge).get
    exact_darcy_admitted

theorem actual_fourier_flux : fourierLaw.fluxValue (fun _ _ => 3) (fun _ => 4) ⟨0, by decide +kernel⟩ = -12 := by
  decide +kernel

theorem actual_darcy_flux : darcyLaw.fluxValue (fun _ _ => 7) (fun _ => 2) ⟨0, by decide +kernel⟩ = -14 := by
  decide +kernel

private def process : SteadyConservation :=
  (SteadyConservation.check source stateSpace fluxSpace fourierLaw heatSource heatResidual).get
    (by decide +kernel)

private def walls : Boundary := ⟨⟨"walls", 0⟩, domain, ["wall"]⟩
private def wall : BoundaryCondition := ⟨"wall", .dirichlet, temperature.unit⟩

private def boundary : TypedBoundary domain process.stateSpace :=
  ⟨⟨"boundary", 0⟩, walls, rfl, rfl, [wall], by
    intro condition membership _
    have exactWall : condition = wall := List.mem_singleton.mp membership
    subst condition
    rfl⟩

private def space : ScientificSpace :=
  ⟨⟨"space", 0⟩, 1, temperature.unit, domain.frame, domain, walls, by decide⟩

private def law : ProbabilityLaw := ⟨⟨"law", 0⟩, "registered", space, space⟩
private def model : Model := ⟨⟨"model", 0⟩, space, law, walls, [process], []⟩

theorem original_physical_model_admitted :
    (PhysicalModel.check model domain process boundary).map
        (fun result => (result.model, result.domain, result.process, result.typedBoundary.boundary)) =
      some (model, domain, process, walls) := by
  decide +kernel

theorem missing_original_process_refused :
    (PhysicalModel.check {model with processes := []} domain process boundary).isNone = true := by
  decide +kernel

theorem changed_model_space_domain_refused :
    (PhysicalModel.check {model with space := {space with domain := {domain with identifier := "other"}}}
      domain process boundary).isNone = true := by
  decide +kernel

theorem changed_model_boundary_refused :
    (PhysicalModel.check {model with boundary := {walls with regions := ["outlet"]}}
      domain process boundary).isNone = true := by
  decide +kernel

theorem exact_balance_has_zero_residual :
    process.residualValue (fun _ => 4) (fun _ => 4) ⟨0, by decide +kernel⟩ = 0 := by
  decide +kernel

theorem exact_imbalance_has_signed_residual :
    process.residualValue (fun _ => 1) (fun _ => 4) ⟨0, by decide +kernel⟩ = -3 := by
  decide +kernel

private def physical : PhysicalModel :=
  (PhysicalModel.check model domain process boundary).get (by decide +kernel)

private def integralTarget : Target physical.model ℚ :=
  ⟨⟨"integral-target", 0⟩, {length := 2, temperature := 1}, .unique, fun value => value = 5⟩
private def squaredTarget : Target physical.model ℚ :=
  ⟨⟨"squared-target", 0⟩, {length := 2, temperature := 2}, .unique, fun value => value = 9⟩
private def qoiSource : SourceIndex := ⟨"selected-qoi", 0⟩

theorem original_qoi_dimensions_admitted :
    ((TypedQoi.check qoiSource physical integralTarget .stateIntegral).map
      (fun qoi => (qoi.source, qoi.functional))) = some (qoiSource, .stateIntegral) ∧
    ((TypedQoi.check qoiSource physical squaredTarget .stateL2Squared).map
      (fun qoi => (qoi.source, qoi.functional))) = some (qoiSource, .stateL2Squared) := by
  decide +kernel

theorem changed_qoi_functional_refused :
    (TypedQoi.check qoiSource physical integralTarget .stateL2Squared).isNone = true := by
  decide +kernel

theorem changed_qoi_output_unit_refused :
    (TypedQoi.check qoiSource physical {squaredTarget with outputUnit := {temperature := 2}}
      .stateL2Squared).isNone = true := by
  decide +kernel

private def destinationFrame : CoordinateFrame :=
  {domain.frame with source := ⟨"destination-frame", 0⟩}

private def destinationDomain : Domain :=
  {domain with source := ⟨"destination-domain", 0⟩, frame := destinationFrame}

private def destinationBoundary : Boundary :=
  {walls with source := ⟨"destination-boundary", 0⟩, domain := destinationDomain}

private def destinationSpace : ScientificSpace :=
  {space with frame := destinationFrame, domain := destinationDomain, boundary := destinationBoundary}

private def destinationLaw : ProbabilityLaw :=
  {law with source := ⟨"destination-law", 0⟩}

private def destinationModel : Model :=
  {model with space := destinationSpace, law := destinationLaw, boundary := destinationBoundary}

private def remap (original destination : String) (reference : String) : String :=
  if reference = original then destination else reference

private def frameMap := remap domain.frame.source.digest destinationFrame.source.digest
private def domainMap := remap domain.source.digest destinationDomain.source.digest
private def lawMap := remap law.source.digest destinationLaw.source.digest
private def boundaryMap := remap walls.source.digest destinationBoundary.source.digest

theorem original_model_transport_maps_admitted :
    (Transport.check model destinationModel frameMap domainMap lawMap boundaryMap).isSome = true := by
  decide +kernel

theorem foreign_original_domain_map_refused :
    (Transport.check model destinationModel frameMap id lawMap boundaryMap).isNone = true := by
  decide +kernel

theorem changed_destination_dimension_refused :
    (Transport.check model {destinationModel with space := {destinationSpace with unit := GeoLean.length}}
      frameMap domainMap lawMap boundaryMap).isNone = true := by
  decide +kernel

#print axioms original_model_transport_maps_admitted
#print axioms foreign_original_domain_map_refused
#print axioms changed_destination_dimension_refused
#print axioms original_qoi_dimensions_admitted
#print axioms changed_qoi_functional_refused
#print axioms changed_qoi_output_unit_refused
#print axioms exact_balance_has_zero_residual
#print axioms exact_imbalance_has_signed_residual
#print axioms original_physical_model_admitted
#print axioms missing_original_process_refused
#print axioms changed_model_space_domain_refused
#print axioms changed_model_boundary_refused
#print axioms actual_fourier_flux
#print axioms actual_darcy_flux
#print axioms exact_fourier_conservation_admitted
#print axioms changed_flux_regularity_refused
#print axioms changed_residual_unit_refused
#print axioms exact_fourier_admitted
#print axioms exact_darcy_admitted
#print axioms exact_fourier_flux_type
#print axioms changed_material_frame_refused
#print axioms changed_material_dimension_refused

end GeoLean.ConstitutiveLawSourceFixture

import GeoLean.Validation.DatedControlMechanismSource
import GeoLean.Validation.DatedControlSharedMaterialGap

/-! Apply the prospectively selected mechanism to each verified material age.
Mixed provenance keeps the compatible original sources and an unresolved
deposition age. -/
namespace GeoLean.Validation.DatedControls

open SharedSystematicConsistency (realBand)

structure DepositionMode (basis : CalibrationBasis) (mechanism : MechanismBasis) where
  material : MaterialMode basis

def DepositionMode.constraint {basis mechanism} (mode : DepositionMode basis mechanism) : AgeConstraint :=
  mechanism.mechanism.project mode.material.materialBand

def DepositionMode.compatibleSources {basis mechanism} (mode : DepositionMode basis mechanism) :
    Option (List SourceComponent) :=
  match mechanism with
  | .mixed _ sources => some (compatibleComponents sources mode.material.materialBand)
  | .inSitu _ | .reworked _ _ => none

def DateReadout.depositionModes {selected control basis limits reference raw original evidence mechanismLimits}
    (readout : DateReadout selected control basis limits reference raw)
    (mechanism : CheckedMechanism selected.scope control selected.adoptedAt original evidence mechanismLimits) :
    Option (List (DepositionMode basis mechanism.decoded.val.basis)) :=
  readout.materialModes.map (List.map fun material => ⟨material⟩)

theorem DateReadout.depositionModes_material
    {selected control basis limits reference raw original evidence mechanismLimits}
    (readout : DateReadout selected control basis limits reference raw)
    (mechanism : CheckedMechanism selected.scope control selected.adoptedAt original evidence mechanismLimits) :
    (readout.depositionModes mechanism).map (List.map DepositionMode.material) = readout.materialModes := by
  cases readout with
  | missing => rfl
  | original checked =>
    simp [DateReadout.depositionModes, DateReadout.materialModes, List.map_map, Function.comp_def]

theorem DepositionMode.deposition_sound {basis mechanism} (mode : DepositionMode basis mechanism)
    {coordinate material laboratory reservoir systematic deposition : ℝ}
    (within : coordinate ∈ mode.material.reading.calibrated.realSupport)
    (labBound : laboratory ∈ realBand mode.material.registered.laboratory.band)
    (reservoirBound : reservoir ∈ realBand mode.material.registered.reservoir.band)
    (systematicBound : systematic ∈ realBand mode.material.registered.systematic.band)
    (calendar : apparentAge basis.timeAxis coordinate = material + laboratory + reservoir + systematic)
    (physical : mechanism.mechanism.Relates material deposition) :
    mode.constraint.Contains deposition :=
  mechanism.mechanism.project_sound _
    (mode.material.material_sound within labBound reservoirBound systematicBound calendar) physical

/-- Project the signed deposition-age gap against an in-situ reference.
An unbounded reworking lead supplies only an upper bound on the gap. -/
def DepositionMode.gapToInSituConstraint {basis mechanism referenceBasis referenceWarrant}
    (mode : DepositionMode basis mechanism)
    (reference : DepositionMode referenceBasis (.inSitu referenceWarrant)) : AgeConstraint :=
  mechanism.mechanism.project (mode.material.materialGapBand reference.material)

/-- Both material readings must admit the same signed systematic value.
The registered mechanism determines which relative deposition bounds survive. -/
theorem DepositionMode.gapToInSitu_sound {basis mechanism referenceBasis referenceWarrant}
    (mode : DepositionMode basis mechanism)
    (reference : DepositionMode referenceBasis (.inSitu referenceWarrant))
    {material deposition referenceMaterial referenceDeposition systematic : ℝ}
    (observed : material + systematic ∈ realBand mode.material.materialWithSystematicBand)
    (referenceObserved :
      referenceMaterial + systematic ∈ realBand reference.material.materialWithSystematicBand)
    (physical : mechanism.mechanism.Relates material deposition)
    (referencePhysical :
      (MechanismBasis.inSitu referenceWarrant).mechanism.Relates referenceMaterial referenceDeposition) :
    (mode.gapToInSituConstraint reference).Contains (deposition - referenceDeposition) := by
  have referenceEqual : referenceMaterial = referenceDeposition := referencePhysical
  rw [← referenceEqual]
  unfold DepositionMode.gapToInSituConstraint
  refine mechanism.mechanism.project_sound _
    (mode.material.materialGap_sound reference.material observed referenceObserved) ?_
  cases mechanism with
  | inSitu warrant =>
    exact congrArg (fun age : ℝ => age - referenceMaterial) physical
  | reworked warrant lead =>
    cases lead with
    | none => exact sub_le_sub_right physical referenceMaterial
    | some band =>
      change (material - referenceMaterial) - (deposition - referenceMaterial) ∈ realBand band
      rw [show (material - referenceMaterial) - (deposition - referenceMaterial) =
        material - deposition by ring]
      exact physical
  | mixed warrant sources => trivial

theorem DepositionMode.mixed_sources_exact {basis warrant sources}
    (mode : DepositionMode basis (.mixed warrant sources)) {compatible : List SourceComponent}
    (selected : mode.compatibleSources = some compatible) :
    mode.constraint = .unresolved ∧
    ∀ source, source ∈ compatible ↔ source ∈ sources ∧
      ∃ age, age ∈ realBand source.materialAge ∧ age ∈ realBand mode.material.materialBand := by
  have exactSources := Option.some.inj selected
  subst compatible
  exact ⟨rfl, fun _ => compatibleComponents_exact⟩

/-- An empty intersection rules out every enrolled source for a material
age in the checked band. The statement keeps the physical source premise explicit. -/
theorem DepositionMode.mixed_sources_adverse {basis warrant sources}
    (mode : DepositionMode basis (.mixed warrant sources)) (empty : mode.compatibleSources = some [])
    {material : ℝ} (observed : material ∈ realBand mode.material.materialBand) :
    ¬ ∃ source ∈ sources, material ∈ realBand source.materialAge :=
  empty_components_adverse (Option.some.inj empty) observed

#print axioms DateReadout.depositionModes_material
#print axioms DepositionMode.deposition_sound
#print axioms DepositionMode.gapToInSitu_sound
#print axioms DepositionMode.mixed_sources_exact
#print axioms DepositionMode.mixed_sources_adverse

end GeoLean.Validation.DatedControls

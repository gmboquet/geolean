import GeoLean.Validation.DatedControlMechanismSource
import GeoLean.Validation.DatedControlProjection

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

theorem DepositionMode.mixed_sources_exact {basis warrant sources}
    (mode : DepositionMode basis (.mixed warrant sources)) {compatible : List SourceComponent}
    (selected : mode.compatibleSources = some compatible) :
    mode.constraint = .unresolved ∧
    ∀ source, source ∈ compatible ↔ source ∈ sources ∧
      ∃ age, age ∈ realBand source.materialAge ∧ age ∈ realBand mode.material.materialBand := by
  have exactSources := Option.some.inj selected
  subst compatible
  exact ⟨rfl, fun _ => compatibleComponents_exact⟩

#print axioms DateReadout.depositionModes_material
#print axioms DepositionMode.deposition_sound
#print axioms DepositionMode.mixed_sources_exact

end GeoLean.Validation.DatedControls

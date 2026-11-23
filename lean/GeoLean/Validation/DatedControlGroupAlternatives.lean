import GeoLean.Validation.DatedControlGroupSystematic

/-! Build the complete group-choice roster from one verified release
entry. The emitted order follows the original dated reading. -/
namespace GeoLean.Validation.DatedControls

open GeoLean.General (SourceIndex)

def GroupRow.modeIdentity {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest} {parameter : ℚ} :
    GroupRow release parameter → Option (String × SourceIndex)
  | .missing _ _ _ => none
  | .original _ _ _ _ _ _ _ _ mode _ => some mode.reading.identity

def DateReadout.modeIdentities {selected control basis limits reference raw}
    (readout : DateReadout selected control basis limits reference raw) : List (Option (String × SourceIndex)) :=
  match readout with
  | .missing => [none]
  | .original reading => reading.decoded.val.modes.map (fun mode => some mode.identity)

def DateReadout.groupAlternatives {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest}
    {control : Control} (permit : DatePermit release control)
    {epochBytes basisBytes basisEvidence} {epoch : EpochCertificate selected.scope epochBytes limits}
    (basis : CheckedBasis selected.scope control selected.adoptedAt epoch basisBytes basisEvidence)
    {reference raw} (reading : DateReadout selected control basis.decoded.val limits reference raw)
    (released : permit.entry.reading = reference)
    {mechanismBytes evidence mechanismLimits archive locationBytes}
    (mechanism : CheckedMechanism selected.scope control selected.adoptedAt mechanismBytes evidence mechanismLimits)
    (horizon : CheckedHorizon selected.scope control.location archive locationBytes)
    (parameter : ℚ)
    (supported : horizon.projected.parameterSupport.1 ≤ parameter ∧ parameter ≤ horizon.projected.parameterSupport.2) :
    List (GroupRow release parameter) :=
  match reading with
  | .missing => [.missing control permit released]
  | .original date =>
    date.materialModes.attach.map (fun mode =>
      .original control permit basis date released mechanism horizon supported mode.val mode.property)

theorem DateReadout.groupAlternatives_identities
    {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest}
    {control : Control} (permit : DatePermit release control)
    {epochBytes basisBytes basisEvidence} {epoch : EpochCertificate selected.scope epochBytes limits}
    (basis : CheckedBasis selected.scope control selected.adoptedAt epoch basisBytes basisEvidence)
    {reference raw} (reading : DateReadout selected control basis.decoded.val limits reference raw)
    (released : permit.entry.reading = reference)
    {mechanismBytes evidence mechanismLimits archive locationBytes}
    (mechanism : CheckedMechanism selected.scope control selected.adoptedAt mechanismBytes evidence mechanismLimits)
    (horizon : CheckedHorizon selected.scope control.location archive locationBytes)
    (parameter : ℚ)
    (supported : horizon.projected.parameterSupport.1 ≤ parameter ∧ parameter ≤ horizon.projected.parameterSupport.2) :
    (reading.groupAlternatives permit basis released mechanism horizon parameter supported).map GroupRow.modeIdentity =
      reading.modeIdentities := by
  cases reading with
  | missing => rfl
  | original date =>
    rw [DateReadout.groupAlternatives, List.map_map]
    change (date.materialModes.attach.map fun mode => some mode.val.reading.identity) =
      date.decoded.val.modes.map (fun mode => some mode.identity)
    rw [List.attach_map_val (f := fun mode : MaterialMode basis.decoded.val => some mode.reading.identity)]
    rw [← date.materialModes_readings, List.map_map]
    rfl

theorem DateReadout.groupAlternatives_control
    {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest}
    {control : Control} (permit : DatePermit release control)
    {epochBytes basisBytes basisEvidence} {epoch : EpochCertificate selected.scope epochBytes limits}
    (basis : CheckedBasis selected.scope control selected.adoptedAt epoch basisBytes basisEvidence)
    {reference raw} (reading : DateReadout selected control basis.decoded.val limits reference raw)
    (released : permit.entry.reading = reference)
    {mechanismBytes evidence mechanismLimits archive locationBytes}
    (mechanism : CheckedMechanism selected.scope control selected.adoptedAt mechanismBytes evidence mechanismLimits)
    (horizon : CheckedHorizon selected.scope control.location archive locationBytes)
    (parameter : ℚ)
    (supported : horizon.projected.parameterSupport.1 ≤ parameter ∧ parameter ≤ horizon.projected.parameterSupport.2)
    {row : GroupRow release parameter}
    (enrolled : row ∈ reading.groupAlternatives permit basis released mechanism horizon parameter supported) :
    row.control = control := by
  cases reading with
  | missing =>
    simp only [DateReadout.groupAlternatives, List.mem_singleton] at enrolled
    subst row
    rfl
  | original date =>
    obtain ⟨mode, _, exact⟩ := List.mem_map.mp enrolled
    rw [← exact]
    rfl

theorem DateReadout.modeIdentities_nonempty {selected control basis limits reference raw}
    (readout : DateReadout selected control basis limits reference raw) : readout.modeIdentities ≠ [] := by
  cases readout with
  | missing => exact List.cons_ne_nil _ _
  | original date =>
    intro empty
    have sameCount := date.exact_modes.length_eq
    simp only [List.length_map] at sameCount
    have length := congrArg List.length empty
    simp only [DateReadout.modeIdentities, List.length_map, List.length_nil] at length
    have hasModes := date.valid_basis_modes.1
    omega

#print axioms DateReadout.groupAlternatives_identities
#print axioms DateReadout.groupAlternatives_control
#print axioms DateReadout.modeIdentities_nonempty

end GeoLean.Validation.DatedControls

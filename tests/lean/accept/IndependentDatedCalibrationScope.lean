import GeoLean.Validation.DatedControlReading

namespace GeoLean.IndependentDatedCalibrationScope

open GeoLean.Validation.DatedControls

/-- The original independent reading uses the prospectively authorized axis
  and modes, and its exact release falls between adoption and publication. -/
theorem independent_original_preserves_basis_and_release
    {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest} {control}
    (permit : DatePermit release control)
    {epochBytes basisBytes evidence} {epoch : EpochCertificate selected.scope epochBytes limits}
    (basis : CheckedBasis selected.scope control selected.adoptedAt epoch basisBytes evidence)
    {reference raw} (reading : VerifiedDate selected control basis.decoded.val reference raw limits)
    (independent : control.role = .independent) (present : permit.entry.reading = some reference) :
    basis.decoded.val.issuedAt ≤ selected.adoptedAt ∧
      selected.adoptedAt < reading.decoded.val.availableAt ∧
      reading.decoded.val.availableAt ≤ publication.publishedAt ∧
      reading.decoded.val.timeAxis ∈ epoch.decoded.val ∧
      ∀ mode ∈ reading.decoded.val.modes, ∃ registered ∈ basis.decoded.val.modes,
        registered.identity = mode.identity := by
  have times := permit.independent_time independent present
  rw [← reading.exact_availability] at times
  refine ⟨basis.prospective, times.1, times.2, ?_, fun _ member => reading.registered_mode member⟩
  rw [reading.exact_axis]
  exact basis.exact_axis

#print axioms independent_original_preserves_basis_and_release

end GeoLean.IndependentDatedCalibrationScope

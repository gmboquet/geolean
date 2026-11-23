import GeoLean.Validation.CoDatumFloodIngress

/-! Pair the exact released water and bed originals on the same adopted
patch. Relabelling a reading or omitting a planned patch cannot supply an
apparently complete projection. -/
namespace GeoLean.Validation.CoDatumFloodObservation

open GeoLean.General (SourceIndex)
open SharedBiasOriginals (Document)
open SharedSystematicConsistency (realBand)
open RegisteredAllowanceCriteria (Warrant)

structure PatchProjection where
  patch : Patch
  readingPins : Pair (Option SourceIndex)
  observed : PartialEnclosure
  law : SourceIndex
  signedWarrant : Warrant
  contrastVariance : ℚ

def PatchProjection.depth (projection : PatchProjection) : DepthRange := projection.observed.depth

theorem PatchProjection.depth_sound (projection : PatchProjection)
    {raw truth error : Pair ℝ} {datum : ℝ} (joint : CoDatum raw truth error datum)
    (water : projection.observed.readings.water.Contains raw.water)
    (bed : projection.observed.readings.bed.Contains raw.bed)
    (errorBound : error.contrast ∈ realBand projection.observed.contrastResidual) :
    projection.depth.Contains (physicalDepth truth) :=
  projection.observed.depth_sound joint water bed errorBound

structure ProjectedPatches (patches : List Patch) where
  rows : List PatchProjection
  exact_geometry : rows.map PatchProjection.patch = patches

inductive ProjectionFailure
  | originalRoster
  | patchRoster
  | missingReservation
  | reading (key : SourceIndex) (code : ReadingFailure)
  deriving DecidableEq, Repr

private def openReading {originals limits} (prepared : PreparedSurvey originals limits)
    (bodies : List Document) (support instrument key : SourceIndex) :
    Except ProjectionFailure (Option SourceIndex × Elevation) := do
  let some chosen := prepared.release.decoded.val.readings.find? (fun item => decide (item.key = key))
    | throw .missingReservation
  let body := chosen.original.bind (fun pin => bodies.find? (fun source => decide (source.measured = pin)))
  let context : ReadingContext :=
    ⟨originals.planSelection.scope, key, instrument, support,
      originals.runSelection.finishedAt, originals.releaseSelection.acquiredAt⟩
  let checked ← (checkReading context limits chosen.original body).mapError (.reading key)
  return (chosen.original, checked.value)

private def projectPatches {originals limits} (prepared : PreparedSurvey originals limits)
    (bodies : List Document) : (patches : List Patch) → List Reservation → List Calibration →
    Except ProjectionFailure (ProjectedPatches patches)
  | [], [], [] => .ok ⟨[], rfl⟩
  | patch :: patches, slot :: slots, basis :: bases => do
    unless slot.support = patch.support ∧ slot.calibration = patch.calibration do throw .patchRoster
    let (waterPin, water) ← openReading prepared bodies patch.support basis.instruments.water slot.keys.water
    let (bedPin, bed) ← openReading prepared bodies patch.support basis.instruments.bed slot.keys.bed
    let rest ← projectPatches prepared bodies patches slots bases
    let first : PatchProjection :=
      ⟨patch, ⟨waterPin, bedPin⟩, ⟨⟨water, bed⟩, basis.residual⟩,
        basis.law, basis.warrant, basis.covariance.entries.variance⟩
    return ⟨first :: rest.rows, congrArg (List.cons patch) rest.exact_geometry⟩
  | _, _, _ => .error .patchRoster

def projectSurvey {originals limits} (prepared : PreparedSurvey originals limits) (bodies : List Document) :
    Except ProjectionFailure (ProjectedPatches prepared.plan.decoded.val.patches) := do
  unless List.Perm (bodies.map Document.measured) prepared.release.decoded.val.readingSources do throw .originalRoster
  projectPatches prepared bodies prepared.plan.decoded.val.patches prepared.partition.decoded.val.reservations
    prepared.method.calibrations.values

#print axioms PatchProjection.depth_sound

end GeoLean.Validation.CoDatumFloodObservation

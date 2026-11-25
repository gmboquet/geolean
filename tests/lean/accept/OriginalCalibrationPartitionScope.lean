import GeoLean.Validation.CalibrationPredictionSource

namespace GeoLean.OriginalCalibrationPartitionScope

open GeoLean.General (SourceIndex)
open GeoLean.Validation

/-- Each independent original evidence role excludes the observation document
  and the underlying observation payload of every selected held-out trial. -/
theorem independent_evidence_excludes_both_held_out_identities
    {originals pins approved study limits bits}
    (checked : CalibrationPredictionSource.Certificate originals pins approved study limits bits)
    (reference : SourceIndex) (independent : reference ∈
      CalibrationPredictionSource.independentReferences originals approved)
    (trial : CalibrationPredictionStudy.OpenedTrial study limits)
    (retained : trial ∈ checked.registered.trials.val) :
    reference.digest ≠ trial.selected.observation.digest ∧ reference.digest ≠ trial.observationDigest := by
  have noReuse := checked.independent reference independent
  constructor
  · intro identity
    exact noReuse (List.mem_flatMap.mpr ⟨trial, retained, by simp [identity]⟩)
  · intro identity
    exact noReuse (List.mem_flatMap.mpr ⟨trial, retained, by simp [identity]⟩)

#print axioms independent_evidence_excludes_both_held_out_identities

end GeoLean.OriginalCalibrationPartitionScope

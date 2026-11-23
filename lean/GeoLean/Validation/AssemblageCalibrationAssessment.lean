import GeoLean.Validation.AssemblageCalibrationSupport

/-! Classify the complete original calibration. An incompatible trial
and an empty intersection are distinct adverse outcomes. -/
namespace GeoLean.Validation.AssemblageObservation

open SharedSystematicConsistency (Band realBand)

inductive CalibrationAssessment {assay reference taphonomy classification plan}
    (batch : CalibrationBatch assay reference taphonomy classification plan)
  | incompatible (adverse : batch.incompatibleIds ≠ [])
  | emptyBand (compatible : batch.incompatibleIds = [])
      (empty : batch.mixtureSupport.2 < batch.mixtureSupport.1)
  | supported (compatible : batch.incompatibleIds = [])
      (nonempty : batch.mixtureSupport.1 ≤ batch.mixtureSupport.2)

def CalibrationBatch.assess {assay reference taphonomy classification plan}
    (batch : CalibrationBatch assay reference taphonomy classification plan) :
    CalibrationAssessment batch :=
  if compatible : batch.incompatibleIds = [] then
    if nonempty : batch.mixtureSupport.1 ≤ batch.mixtureSupport.2 then .supported compatible nonempty
    else .emptyBand compatible (lt_of_not_ge nonempty)
  else .incompatible compatible

def CalibrationAssessment.band? {assay reference taphonomy classification plan}
    {batch : CalibrationBatch assay reference taphonomy classification plan} :
    CalibrationAssessment batch → Option Band
  | .supported _ _ => some batch.mixtureSupport
  | .emptyBand _ _ | .incompatible _ => none

theorem CalibrationAssessment.band_exact {assay reference taphonomy classification plan}
    {batch : CalibrationBatch assay reference taphonomy classification plan}
    (assessment : CalibrationAssessment batch) (band : Band) :
    assessment.band? = some band ↔
      batch.incompatibleIds = [] ∧ batch.mixtureSupport.1 ≤ batch.mixtureSupport.2 ∧
        band = batch.mixtureSupport := by
  cases assessment with
  | incompatible adverse => simp [band?, adverse]
  | emptyBand _ empty => simp [band?, not_le_of_gt empty]
  | supported compatible nonempty => simp [band?, compatible, nonempty, eq_comm]

theorem CalibrationBatch.assess_supported_iff {assay reference taphonomy classification plan}
    (batch : CalibrationBatch assay reference taphonomy classification plan) :
    batch.assess.band? = some batch.mixtureSupport ↔
      batch.incompatibleIds = [] ∧
        ∃ fraction ∈ realBand (0, 1), ∀ event ∈ batch.events, event.Supports fraction := by
  rw [CalibrationAssessment.band_exact, batch.mixtureSupport_feasible]
  simp

theorem CalibrationBatch.assess_fraction_iff {assay reference taphonomy classification plan}
    (batch : CalibrationBatch assay reference taphonomy classification plan) (fraction : ℝ) :
    (∃ band, batch.assess.band? = some band ∧ fraction ∈ realBand band) ↔
      batch.incompatibleIds = [] ∧ fraction ∈ realBand (0, 1) ∧
        ∀ event ∈ batch.events, event.Supports fraction := by
  constructor
  · rintro ⟨band, assessed, member⟩
    obtain ⟨compatible, _, rfl⟩ := (batch.assess.band_exact band).mp assessed
    exact ⟨compatible, (batch.mixtureSupport_exact fraction).mp member⟩
  · rintro ⟨compatible, unit, events⟩
    exact ⟨batch.mixtureSupport, batch.assess_supported_iff.mpr ⟨compatible, fraction, unit, events⟩,
      (batch.mixtureSupport_exact fraction).mpr ⟨unit, events⟩⟩

#print axioms CalibrationAssessment.band_exact
#print axioms CalibrationBatch.assess_supported_iff
#print axioms CalibrationBatch.assess_fraction_iff

end GeoLean.Validation.AssemblageObservation

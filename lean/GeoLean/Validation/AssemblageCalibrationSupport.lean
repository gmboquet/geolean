import GeoLean.Validation.AssemblageCalibrationBatch

/-! Intersect the verified event bands on one shared mixture coordinate.
The resulting rational band represents the full set of real solutions. -/
namespace GeoLean.Validation.AssemblageObservation

open SharedSystematicConsistency (Band realBand)

def CalibrationEventReplay.Supports {assay reference taphonomy classification declared bits risk}
    {trials : CheckedReferenceTrials assay reference taphonomy classification declared}
    (event : CalibrationEventReplay trials bits risk) (fraction : ℝ) : Prop :=
  ((1 - fraction) * (event.endmembers.1 : ℝ) + fraction * (event.endmembers.2 : ℝ)) ∈
    realBand event.probabilityBand

def intersectCalibrationEvents {assay reference taphonomy classification declared bits risk}
    {trials : CheckedReferenceTrials assay reference taphonomy classification declared}
    (support : Band) (events : List (CalibrationEventReplay trials bits risk)) : Band :=
  events.foldl (fun remaining event => event.restrict remaining) support

theorem intersectCalibrationEvents_exact {assay reference taphonomy classification declared bits risk}
    {trials : CheckedReferenceTrials assay reference taphonomy classification declared}
    (support : Band) (events : List (CalibrationEventReplay trials bits risk)) (fraction : ℝ) :
    fraction ∈ realBand (intersectCalibrationEvents support events) ↔
      fraction ∈ realBand support ∧ ∀ event ∈ events, event.Supports fraction := by
  induction events generalizing support with
  | nil => simp [intersectCalibrationEvents]
  | cons event rest ih =>
    change fraction ∈ realBand (intersectCalibrationEvents (event.restrict support) rest) ↔ _
    rw [ih, event.restrict_exact]
    simp only [CalibrationEventReplay.Supports, List.forall_mem_cons, and_assoc]

def CalibrationBatch.mixtureSupport {assay reference taphonomy classification plan}
    (batch : CalibrationBatch assay reference taphonomy classification plan) : Band :=
  intersectCalibrationEvents (0, 1) batch.events

theorem CalibrationBatch.mixtureSupport_exact {assay reference taphonomy classification plan}
    (batch : CalibrationBatch assay reference taphonomy classification plan) (fraction : ℝ) :
    fraction ∈ realBand batch.mixtureSupport ↔
      fraction ∈ realBand (0, 1) ∧ ∀ event ∈ batch.events, event.Supports fraction :=
  intersectCalibrationEvents_exact (0, 1) batch.events fraction

theorem CalibrationBatch.mixtureSupport_feasible {assay reference taphonomy classification plan}
    (batch : CalibrationBatch assay reference taphonomy classification plan) :
    batch.mixtureSupport.1 ≤ batch.mixtureSupport.2 ↔
      ∃ fraction ∈ realBand (0, 1), ∀ event ∈ batch.events, event.Supports fraction := by
  constructor
  · intro ordered
    let fraction : ℝ := batch.mixtureSupport.1
    have inside : fraction ∈ realBand batch.mixtureSupport := by
      exact ⟨le_rfl, by dsimp [fraction]; exact_mod_cast ordered⟩
    obtain ⟨unit, all⟩ := (batch.mixtureSupport_exact fraction).mp inside
    exact ⟨fraction, unit, all⟩
  · rintro ⟨fraction, unit, all⟩
    have inside := (batch.mixtureSupport_exact fraction).mpr ⟨unit, all⟩
    exact_mod_cast inside.1.trans inside.2

#print axioms intersectCalibrationEvents_exact
#print axioms CalibrationBatch.mixtureSupport_exact
#print axioms CalibrationBatch.mixtureSupport_feasible

end GeoLean.Validation.AssemblageObservation

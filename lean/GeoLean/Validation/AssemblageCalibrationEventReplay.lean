import GeoLean.Validation.AssemblageCalibrationPreimage

/-! Derive an enrolled event's exact constraint from its original assay
and joined reference trials. Both dyadic inversions share the same
registered precision and allocated one-sided risk. -/
namespace GeoLean.Validation.AssemblageObservation

open SharedSystematicConsistency (Band realBand)

structure CalibrationEventReplay {assay reference taphonomy classification declared}
    (trials : CheckedReferenceTrials assay reference taphonomy classification declared)
    (bits : ℕ) (risk : ℚ) where
  event : AssayCalibrationEvent
  enrolled : event ∈ calibrationEventRoster assay
  interval : CalibrationEventInterval (trials.eventCounts event.response event.paths) bits risk

def replayCalibrationEvent {assay reference taphonomy classification declared}
    (trials : CheckedReferenceTrials assay reference taphonomy classification declared)
    (event : AssayCalibrationEvent) (enrolled : event ∈ calibrationEventRoster assay)
    {bits : ℕ} {risk : ℚ} (positiveRisk : 0 < risk) (belowOne : risk < 1) :
    CalibrationEventReplay trials bits risk where
  event := event
  enrolled := enrolled
  interval := calibrationEventInterval _ (countStatuses_sound _) positiveRisk belowOne

def CalibrationEventReplay.counts {assay reference taphonomy classification declared bits risk}
    {trials : CheckedReferenceTrials assay reference taphonomy classification declared}
    (replayed : CalibrationEventReplay trials bits risk) : CalibrationCounts :=
  trials.eventCounts replayed.event.response replayed.event.paths

def CalibrationEventReplay.endmembers {assay reference taphonomy classification declared bits risk}
    {trials : CheckedReferenceTrials assay reference taphonomy classification declared}
    (replayed : CalibrationEventReplay trials bits risk) : Band :=
  eventEndmembers replayed.event.paths

def CalibrationEventReplay.probabilityBand {assay reference taphonomy classification declared bits risk}
    {trials : CheckedReferenceTrials assay reference taphonomy classification declared}
    (replayed : CalibrationEventReplay trials bits risk) : Band :=
  (replayed.interval.lower, replayed.interval.upper)

def CalibrationEventReplay.restrict {assay reference taphonomy classification declared bits risk}
    {trials : CheckedReferenceTrials assay reference taphonomy classification declared}
    (replayed : CalibrationEventReplay trials bits risk) (support : Band) : Band :=
  eventParameterSupport support replayed.endmembers replayed.probabilityBand

theorem CalibrationEventReplay.exact_event {assay reference taphonomy classification declared bits risk}
    {trials : CheckedReferenceTrials assay reference taphonomy classification declared}
    (replayed : CalibrationEventReplay trials bits risk) :
    replayed.event.response ∈ assay.assemblages ∧
      replayed.event.paths ∈ calibrationEvents assay.taxa replayed.event.response :=
  (calibrationEventRoster_exact assay replayed.event).mp replayed.enrolled

theorem CalibrationEventReplay.counts_feasible {assay reference taphonomy classification declared bits risk}
    {trials : CheckedReferenceTrials assay reference taphonomy classification declared}
    (replayed : CalibrationEventReplay trials bits risk) :
    replayed.counts.hits + replayed.counts.exclusions ≤ replayed.counts.opportunities :=
  countStatuses_sound _

theorem CalibrationEventReplay.restrict_exact {assay reference taphonomy classification declared bits risk}
    {trials : CheckedReferenceTrials assay reference taphonomy classification declared}
    (replayed : CalibrationEventReplay trials bits risk) (support : Band) (fraction : ℝ) :
    fraction ∈ realBand (replayed.restrict support) ↔
      fraction ∈ realBand support ∧
        ((1 - fraction) * (replayed.endmembers.1 : ℝ) + fraction * (replayed.endmembers.2 : ℝ)) ∈
          realBand replayed.probabilityBand :=
  eventParameterSupport_exact support replayed.endmembers replayed.probabilityBand fraction

#print axioms CalibrationEventReplay.exact_event
#print axioms CalibrationEventReplay.counts_feasible
#print axioms CalibrationEventReplay.restrict_exact

end GeoLean.Validation.AssemblageObservation

import BlockSeverity

namespace GeoLean.BlockSeverityFixture

open GeoLean.Flooding.R04.BlockSeverity

-- Preserve the scheduled slot and its member while changing its value to missing.
def alteredControl : Member :=
  {controlA with candidate := {controlA.candidate with depths := controlA.candidate.depths.modify 1 (fun _ => none)}}

def altered : Cohort :=
  {original with blocks := original.blocks.modify 0 (fun block => block.modify 2 (fun _ => alteredControl))}

theorem substituted_depth_slot_refused : (check original altered).isNone = true := by
  decide +kernel

theorem missing_control_occurrence_is_unresolved :
    alteredControl.candidate.occurrence alteredControl.wetThreshold = .unresolved ∧
    alteredControl.noFloodDecision = .unresolved ∧
    alteredControl.observed = controlA.observed := by
  decide +kernel

theorem same_denominator_retains_unresolved_control_loss :
    (check altered altered).isSome = true ∧
    controlComponents altered = [(0, .unresolved), (1, .within)] ∧
    (controlComponents altered).length = (controlComponents original).length ∧
    meanBounds ((controlComponents altered).map Prod.snd) = (0, 1 / 2) ∧
    extremeComponents altered = extremeComponents original ∧
    (altered.blocks.map (fun block => block.map Member.name)) =
      (original.blocks.map (fun block => block.map Member.name)) := by
  decide +kernel

#print axioms substituted_depth_slot_refused
#print axioms missing_control_occurrence_is_unresolved
#print axioms same_denominator_retains_unresolved_control_loss

end GeoLean.BlockSeverityFixture

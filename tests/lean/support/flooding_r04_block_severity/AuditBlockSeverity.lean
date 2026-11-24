import BlockSeverity
import BlockSeverityNegative

open GeoLean.Flooding.R04.BlockSeverity
open GeoLean.BlockSeverityFixture

set_option pp.fullNames true

namespace GeoLean.BlockSeverityAudit

def checkedOriginal : Checked original original :=
  (check original original).get frozen_cohort_admitted

theorem original_component_denominators_match :
    (extremeComponents original).length = 2 ∧ (controlComponents original).length = 2 :=
  ⟨checkedOriginal.retains_registered_block_counts.2.2.1,
    checkedOriginal.retains_registered_block_counts.2.2.2.2⟩

theorem certified_dry_control_retains_every_depth_slot :
    (∀ entry ∈ controlA.candidate.depths, ∃ band, entry = some band ∧ band.upper < controlA.wetThreshold) ∧
    (∀ entry ∈ controlA.observed.depths, ∃ band, entry = some band ∧ band.upper < controlA.wetThreshold) := by
  have dry := controlA.no_flood_within_iff.mp peak_lower_and_dry_upper_rules.2.2
  exact ⟨(below_requires_all_slots dry.2).2, (below_requires_all_slots dry.1).2⟩

end GeoLean.BlockSeverityAudit

#check @GeoLean.Flooding.R04.BlockSeverity.below_requires_all_slots
#check @GeoLean.Flooding.R04.BlockSeverity.missing_precludes_below
#check @GeoLean.Flooding.R04.BlockSeverity.Member.no_flood_within_iff
#check @GeoLean.Flooding.R04.BlockSeverity.worst_encloses
#check @GeoLean.Flooding.R04.BlockSeverity.check_accepts
#check @GeoLean.Flooding.R04.BlockSeverity.Checked.retains_registered_block_counts
#check @GeoLean.Flooding.R04.BlockSeverity.equal_weight_mean_encloses
#check @GeoLean.BlockSeverityFixture.frozen_cohort_admitted
#check @GeoLean.BlockSeverityFixture.peak_lower_and_dry_upper_rules
#check @GeoLean.BlockSeverityFixture.severity_and_control_component_losses
#check @GeoLean.BlockSeverityFixture.component_denominators_and_means
#check @GeoLean.BlockSeverityFixture.substituted_depth_slot_refused
#check @GeoLean.BlockSeverityFixture.missing_control_occurrence_is_unresolved
#check @GeoLean.BlockSeverityFixture.same_denominator_retains_unresolved_control_loss
#check @GeoLean.BlockSeverityAudit.original_component_denominators_match
#check @GeoLean.BlockSeverityAudit.certified_dry_control_retains_every_depth_slot

#print axioms GeoLean.Flooding.R04.BlockSeverity.below_requires_all_slots
#print axioms GeoLean.Flooding.R04.BlockSeverity.missing_precludes_below
#print axioms GeoLean.Flooding.R04.BlockSeverity.Member.no_flood_within_iff
#print axioms GeoLean.Flooding.R04.BlockSeverity.worst_encloses
#print axioms GeoLean.Flooding.R04.BlockSeverity.check_accepts
#print axioms GeoLean.Flooding.R04.BlockSeverity.Checked.retains_registered_block_counts
#print axioms GeoLean.Flooding.R04.BlockSeverity.equal_weight_mean_encloses
#print axioms GeoLean.BlockSeverityFixture.frozen_cohort_admitted
#print axioms GeoLean.BlockSeverityFixture.peak_lower_and_dry_upper_rules
#print axioms GeoLean.BlockSeverityFixture.severity_and_control_component_losses
#print axioms GeoLean.BlockSeverityFixture.component_denominators_and_means
#print axioms GeoLean.BlockSeverityFixture.substituted_depth_slot_refused
#print axioms GeoLean.BlockSeverityFixture.missing_control_occurrence_is_unresolved
#print axioms GeoLean.BlockSeverityFixture.same_denominator_retains_unresolved_control_loss
#print axioms GeoLean.BlockSeverityAudit.original_component_denominators_match
#print axioms GeoLean.BlockSeverityAudit.certified_dry_control_retains_every_depth_slot

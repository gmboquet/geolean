import ExcavationContactFixture
import ExcavationContactFixtureNegative

namespace GeoLean.ExcavationContactAudit

open GeoLean.Minerals.R02.ExcavationContact
open GeoLean.ExcavationContactFixture

def checkedOriginal : Checked original original :=
  (check original original).get exact_stages_admitted

def finalStage : Stage := original.stages[2]'(by decide +kernel)

theorem final_stage_negative_for_all_admitted_pressures {pressure : ℚ}
    (contained : finalStage.porePressure.Contains pressure) :
    0 < finalStage.normalForce - pressure * finalStage.area ∧ finalStage.margin pressure < 0 := by
  have member : finalStage ∈ original.stages := by decide +kernel
  have verdict : finalStage.assessment.verdict = .negativeMargin := by decide +kernel
  have verified := checkedOriginal.stage_margin_sound member contained
  have signed := verified.2.2.2
  rw [verdict] at signed
  exact ⟨verified.1, signed⟩

theorem exact_effective_normal_force_lower_limits :
    (original.stages.map fun stage => stage.normalForce - stage.porePressure.upper * stage.area) =
      [90, 66, 56] := by
  decide +kernel

theorem exact_bands_do_not_discharge_substituted_verdict :
    altered.assessments.map Assessment.margin = original.assessments.map Assessment.margin ∧
      (check altered altered).isNone = true := by
  exact ⟨by decide +kernel, substituted_verdict_refused_under_reselection⟩

end GeoLean.ExcavationContactAudit

set_option pp.fullNames true

#check @GeoLean.Minerals.R02.ExcavationContact.classify_sound
#check @GeoLean.Minerals.R02.ExcavationContact.Stage.margin_eq_pressureLaw
#check @GeoLean.Minerals.R02.ExcavationContact.Stage.contact_compression
#check @GeoLean.Minerals.R02.ExcavationContact.Stage.margin_enclosed
#check @GeoLean.Minerals.R02.ExcavationContact.check_accepts
#check @GeoLean.Minerals.R02.ExcavationContact.Checked.stage_margin_sound
#check @GeoLean.ExcavationContactFixture.exact_stages_admitted
#check @GeoLean.ExcavationContactFixture.exact_three_stage_margins
#check @GeoLean.ExcavationContactFixture.positive_lower_sum_retains_negative_stage
#check @GeoLean.ExcavationContactFixture.substituted_verdict_refused
#check @GeoLean.ExcavationContactFixture.unchanged_original_stage_and_negative_band
#check @GeoLean.ExcavationContactFixture.substituted_verdict_refused_under_reselection
#check @GeoLean.ExcavationContactAudit.final_stage_negative_for_all_admitted_pressures
#check @GeoLean.ExcavationContactAudit.exact_effective_normal_force_lower_limits
#check @GeoLean.ExcavationContactAudit.exact_bands_do_not_discharge_substituted_verdict

#print axioms GeoLean.Minerals.R02.ExcavationContact.classify_sound
#print axioms GeoLean.Minerals.R02.ExcavationContact.Stage.margin_eq_pressureLaw
#print axioms GeoLean.Minerals.R02.ExcavationContact.Stage.contact_compression
#print axioms GeoLean.Minerals.R02.ExcavationContact.Stage.margin_enclosed
#print axioms GeoLean.Minerals.R02.ExcavationContact.check_accepts
#print axioms GeoLean.Minerals.R02.ExcavationContact.Checked.stage_margin_sound
#print axioms GeoLean.ExcavationContactFixture.exact_stages_admitted
#print axioms GeoLean.ExcavationContactFixture.exact_three_stage_margins
#print axioms GeoLean.ExcavationContactFixture.positive_lower_sum_retains_negative_stage
#print axioms GeoLean.ExcavationContactFixture.substituted_verdict_refused
#print axioms GeoLean.ExcavationContactFixture.unchanged_original_stage_and_negative_band
#print axioms GeoLean.ExcavationContactFixture.substituted_verdict_refused_under_reselection
#print axioms GeoLean.ExcavationContactAudit.final_stage_negative_for_all_admitted_pressures
#print axioms GeoLean.ExcavationContactAudit.exact_effective_normal_force_lower_limits
#print axioms GeoLean.ExcavationContactAudit.exact_bands_do_not_discharge_substituted_verdict

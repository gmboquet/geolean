import GeoLean.Statistics.RegisteredJointConfirmation
import Mathlib.Tactic.Eval

namespace GeoLean.RegisteredJointFixture

open GeoLean.CoupledJoint GeoLean.Statistics.RegisteredJointConfirmation

set_option maxRecDepth 100000
set_option maxHeartbeats 80000000

private def original : String := include_str "../../fixtures/e2e_joint_confirmation/registration.json"
private def read (text : String) := replayRegistration text.toUTF8.data.toList

theorem original_accepted : (read original).isSome = true := by decide +kernel

private def frozen := (read original).get original_accepted

theorem four_target_coverage (θ : ℝ) (u v : Target → ℝ)
    (post : (frozen.science.posterior.1 : ℝ) ≤ θ ∧ θ ≤ (frozen.science.posterior.2 : ℝ))
    (gradual : ∀ i, ((frozen.science.gradual.reference i).1 : ℝ) ≤ u i ∧
      u i ≤ ((frozen.science.gradual.reference i).2 : ℝ))
    (pulsed : ∀ i, ((frozen.science.pulsed.reference i).1 : ℝ) ≤ v i ∧
      v i ≤ ((frozen.science.pulsed.reference i).2 : ℝ)) :
    19/20 ≤ 1 - tapeExpect (miss (CoversAll frozen.science θ u v)) 256 0 0 := by
  have registration := (read original).eq_some_of_isSome original_accepted
  exact coverage frozen.science (registration_sound registration).2.1 θ u v post gradual pulsed

theorem reported_four_target_containment {tape : Array UInt8} {registrationDigest tapeDigest : String}
    {document : List UInt8} {report : Report}
    (accepted : replayReport frozen.science tape registrationDigest tapeDigest document = some report)
    (θ : ℝ) (u v : Target → ℝ)
    (post : (frozen.science.posterior.1 : ℝ) ≤ θ ∧ θ ≤ (frozen.science.posterior.2 : ℝ))
    (gradual : ∀ i, ((frozen.science.gradual.reference i).1 : ℝ) ≤ u i ∧
      u i ≤ ((frozen.science.gradual.reference i).2 : ℝ))
    (pulsed : ∀ i, ((frozen.science.pulsed.reference i).1 : ℝ) ≤ v i ∧
      v i ≤ ((frozen.science.pulsed.reference i).2 : ℝ)) :
    List.Forall₂ (fun (entry : String × ℕ) campaign => campaign.gradual = gradualCount tape entry.2 ∧
      (campaign.success = true → CoversAll frozen.science θ u v (gradualCount tape entry.2)))
      campaignNames.zipIdx report.campaigns := by
  have registration := (read original).eq_some_of_isSome original_accepted
  exact (replayReport_evidence accepted).covers (registration_sound registration).2.1 θ u v post gradual pulsed

theorem original_study_joint_warrant {pins : Custody} {raw : Originals}
    {limits : GeoLean.Wire.Limits} {result : Replayed}
    (accepted : replayOriginals pins raw limits = .ok result)
    (θ : ℝ) (u v : Target → ℝ)
    (post : (result.registration.science.posterior.1 : ℝ) ≤ θ ∧ θ ≤ (result.registration.science.posterior.2 : ℝ))
    (gradual : ∀ i, ((result.registration.science.gradual.reference i).1 : ℝ) ≤ u i ∧
      u i ≤ ((result.registration.science.gradual.reference i).2 : ℝ))
    (pulsed : ∀ i, ((result.registration.science.pulsed.reference i).1 : ℝ) ≤ v i ∧
      v i ≤ ((result.registration.science.pulsed.reference i).2 : ℝ)) :
    (19/20 ≤ 1 - tapeExpect (miss (CoversAll result.registration.science θ u v)) 256 0 0) ∧
    result.report.campaigns.length = 20 ∧
    result.report.successful = result.report.campaigns.countP Campaign.success ∧
    List.Forall₂ (fun (entry : String × ℕ) campaign => campaign.gradual = gradualCount raw.tape entry.2 ∧
      (campaign.success = true → CoversAll result.registration.science θ u v (gradualCount raw.tape entry.2)))
      campaignNames.zipIdx result.report.campaigns := by
  obtain ⟨bound, roster, score, covered⟩ := replayOriginals_joint_warrant accepted θ u v post gradual pulsed
  exact ⟨bound, roster.trans (by decide +kernel), score, covered⟩

private def changedCount : String := eval% (original.replace r#""sample_size": 256,"# r#""sample_size": 255,"#)
private def changedStop : String := eval% (original.replace "one fixed tape" "retry until successful")

theorem changed_count_refused : (read changedCount).isNone = true := by decide +kernel
theorem changed_stopping_refused : (read changedStop).isNone = true := by decide +kernel

#print axioms original_accepted
#print axioms four_target_coverage
#print axioms reported_four_target_containment
#print axioms original_study_joint_warrant
#print axioms changed_count_refused
#print axioms changed_stopping_refused

end GeoLean.RegisteredJointFixture

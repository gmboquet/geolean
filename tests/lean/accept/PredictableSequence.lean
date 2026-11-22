import GeoLean.Statistics.ContinuousPredictableSequence
import GeoLean.Statistics.AdaptiveRiskWarrants

namespace GeoLean.PredictableSequenceFixture

open GeoLean.General (SourceIndex)
open GeoLean.Statistics
open PredictableSequenceSource ContinuousPredictableSequence
open GeoLean.Wire MeasureTheory
open scoped unitInterval

set_option maxRecDepth 20000
set_option maxHeartbeats 9000000

private def allRequest := include_str "../../fixtures/predictable_sequence/all-times-request.json"
private def allPacket := include_str "../../fixtures/predictable_sequence/all-times-risk.json"
private def stopRequest := include_str "../../fixtures/predictable_sequence/stopped-request.json"
private def stopPacket := include_str "../../fixtures/predictable_sequence/stopped-risk.json"
private def raw (text : String) := text.toUTF8.data.toList
private def limits : Limits := {bytes := 4096}

deriving instance DecidableEq for Packet

private def exactScope : Scope :=
  ⟨⟨"sha256:c89bfc1b7539b2e0ed142c6237f9949b4ff436cfd0bcc5a388cc1c104a56217b", 84⟩,
   ⟨"sha256:a3e47f6f81c1d35997bcb34794dcde6c8b95f24bad5a78bd91017857a8148dbd", 102⟩,
   ⟨"sha256:9fb45e3b98fcd993bf25fd810e46d07a6a20bb8ce0d00bec6aa8ec8854f072dc", 109⟩,
   ⟨"sha256:a8074a74a868e413b85f21fcae817459cce13058ab1518ee67e0494b37bb3310", 88⟩⟩
private def stopOriginal : SourceIndex :=
  ⟨"sha256:a170e1e73ad39c69f17059e860c00320f731e5d6b552df92e33adc49a2e13635", 108⟩

private def declared (goal : Goal) : Declaration := ⟨exactScope, claim, goal⟩
private def reported (goal : Goal) : Packet := ⟨declared goal, 1 / 20⟩

private def allChecked : OriginalCertificate (raw allRequest) (raw allPacket) limits :=
  ⟨declared .allTimes, reported .allTimes, by decide +kernel, by decide +kernel,
    ⟨rfl, by decide +kernel, by decide +kernel, rfl⟩⟩

private def stopChecked : OriginalCertificate (raw stopRequest) (raw stopPacket) limits :=
  ⟨declared (.stopped stopOriginal), reported (.stopped stopOriginal), by decide +kernel, by decide +kernel,
    ⟨rfl, by decide +kernel, by decide +kernel, rfl⟩⟩

private def accepts (selected submitted : String) (goal : Goal) : Bool :=
  match replay (raw selected) (raw submitted) limits with
  | .ok checked => decide (checked.selected = declared goal ∧ checked.packet.globalRisk = 1 / 20)
  | .error _ => false

#guard accepts allRequest allPacket .allTimes
#guard accepts stopRequest stopPacket (.stopped stopOriginal)

private noncomputable def interpreted (goal : Goal) : Interpretation (Ω := I) (declared goal) where
  originals := exactScope
  exact_scope := rfl
  law := UniformUnit.law
  probability := inferInstance
  filtration := information
  ideal := ideal
  numerical := numerical
  mean := mean
  proxies := proxy
  exact_proxies := exact_proxies
  adapted := adapted
  initial_moment := initial_moment
  conditional_moments := later_moment
  numerical_error := fun i sample => (exact_numerical_error i sample).le

private noncomputable def registered : RegisteredStopping (interpreted (.stopped stopOriginal)) :=
  ⟨stopOriginal, rfl, stopping, stopping_lawful⟩

theorem original_all_times_covers_the_continuous_process :
    UniformUnit.law.real {observation | ∃ time, (interpreted .allTimes).misses time observation} ≤ (1 / 20 : ℝ) := by
  have coverage := allChecked.checked.all_times rfl (interpreted .allTimes)
  simpa only [allChecked, reported, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using coverage

theorem original_registered_stop_uses_the_declared_rule :
    UniformUnit.law.real {observation | (interpreted (.stopped stopOriginal)).misses
          (stopping observation) observation} ≤ (1 / 20 : ℝ) := by
  have coverage := stopChecked.checked.at_registered_stop (interpreted (.stopped stopOriginal)) registered
  simpa only [stopChecked, reported, registered, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using coverage

private def refusal (selected submitted : String) : Option Failure :=
  match replay (raw selected) (raw submitted) limits with
  | .error failure => some failure
  | .ok _ => none

private def changeAll (before after : String) : Option Failure :=
  refusal (allRequest.replace before after) (allPacket.replace before after)

#guard refusal allRequest stopPacket == some .scopeMismatch
#guard refusal stopRequest allPacket == some .scopeMismatch
#guard changeAll r#"{"kind":"all_times"}"# r#"{"kind":"fixed_time","time":0}"# == some .unsupportedGoal
#guard refusal allRequest (allPacket.replace r#""global_risk":"1/20""# r#""global_risk":"1/100""#) ==
  some .riskMismatch
#guard changeAll r#""variance_decay":"1/2""# r#""variance_decay":"1/1""# == some .invalidSchedule
#guard changeAll r#""initial_variance":"1/4""# r#""initial_variance":"0/1""# == some .invalidSchedule
#guard changeAll r#""multiplier":"2/1""# r#""multiplier":"0/1""# == some .invalidSchedule
#guard changeAll r#""numerical_error":"1/1000""# r#""numerical_error":"-1/1000""# == some .invalidSchedule
#guard refusal allRequest (allPacket.replace r#""dimension":[0,0,0,0,0,0,0]"#
    r#""dimension":[1,0,0,0,0,0,0]"#) == some .scopeMismatch
#guard refusal stopRequest (stopPacket.replace
    "a170e1e73ad39c69f17059e860c00320f731e5d6b552df92e33adc49a2e13635"
    "0170e1e73ad39c69f17059e860c00320f731e5d6b552df92e33adc49a2e13635") == some .scopeMismatch
#guard refusal stopRequest (stopPacket.replace
    "a3e47f6f81c1d35997bcb34794dcde6c8b95f24bad5a78bd91017857a8148dbd"
    "03e47f6f81c1d35997bcb34794dcde6c8b95f24bad5a78bd91017857a8148dbd") == some .scopeMismatch
#guard refusal allRequest (allPacket.replace
    "c89bfc1b7539b2e0ed142c6237f9949b4ff436cfd0bcc5a388cc1c104a56217b"
    "089bfc1b7539b2e0ed142c6237f9949b4ff436cfd0bcc5a388cc1c104a56217b") == some .scopeMismatch
#guard refusal allRequest (allPacket.replace r#""numerical_process":"# r#""opaque_process":"#) ==
  some .packetRejected
#guard refusal stopRequest (stopPacket.replace r#""global_risk":"# r#""fixed_target_covered":true,"global_risk":"#) ==
  some .packetRejected

private def stoppedTicket : AdaptiveRiskUse.Ticket :=
  ⟨⟨⟨"sha256:5bcbf8b1e74e68cc6c6bd0c501d5340577009a5c051bc1a1cc9005de8c7a5722", 119⟩, ⟨"sha256:529291cb118734c6206d7316785e71ddbc72113deca6f509c17635883c9fc167", 909⟩, 1 / 20⟩,
    .registeredStop exactScope.filtration stopOriginal⟩

theorem original_stop_bounds_the_adaptive_ticket (campaign : AdaptiveRiskUse.Declaration)
    (sameLaw : exactScope.law = campaign.law) :
    Risk.Bound UniformUnit.law
      {observation | (interpreted (.stopped stopOriginal)).misses (stopping observation) observation}
      (1 / 20 : ℝ) := by
  let witness : AdaptiveRiskUse.StoppedWarrant campaign stoppedTicket UniformUnit.law
      {observation | (interpreted (.stopped stopOriginal)).misses (stopping observation) observation} :=
    { requestBytes := raw stopRequest
      reportBytes := raw stopPacket
      limits := limits
      certificate := stopChecked
      meaning := interpreted (.stopped stopOriginal)
      stopping := registered
      exact_law_original := sameLaw
      exact_method := rfl
      exact_warrant_size := by decide +kernel
      exact_law := rfl
      exact_event := rfl
      charged_risk := le_rfl }
  have bound := witness.bound
  simpa only [stoppedTicket, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using bound

#print axioms original_stop_bounds_the_adaptive_ticket
#print axioms original_all_times_covers_the_continuous_process
#print axioms original_registered_stop_uses_the_declared_rule

end GeoLean.PredictableSequenceFixture

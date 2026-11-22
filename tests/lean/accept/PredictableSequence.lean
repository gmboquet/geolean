import GeoLean.Statistics.ContinuousPredictableSequence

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

#print axioms original_all_times_covers_the_continuous_process
#print axioms original_registered_stop_uses_the_declared_rule

end GeoLean.PredictableSequenceFixture

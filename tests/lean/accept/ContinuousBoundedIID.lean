import GeoLean.Statistics.BoundedIIDSource
import GeoLean.Statistics.ContinuousBoundedIID

namespace GeoLean.ContinuousBoundedIIDFixture

open GeoLean.Statistics ContinuousBoundedIID
open GeoLean.Statistics.BoundedIIDSource
open GeoLean.Wire MeasureTheory
open scoped BigOperators unitInterval

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

private def packetText := include_str "../../fixtures/proof_program_replay/mean-source.json"
private def requestText := include_str "../../fixtures/proof_program_replay/mean-request.json"
private def raw (text : String) := text.toUTF8.data.toList
private def limits : Limits := {bytes := 4096}

private def parameters : BoundedIID.Parameters :=
  ⟨1000, 0, 1, 1 / 1000, 1 / 20, 51 / 1000, 1 / 20, 4⟩
private def requested : Claim := claim parameters
private def checked : Σ c : Claim, OriginalCertificate (raw packetText) (raw requestText) limits c :=
  ⟨requested, ⟨parameters, by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩⟩

#guard match replay (raw packetText) (raw requestText) limits with
  | .ok result => decide (result.1 = requested ∧ result.2.parameters.degree = 4)
  | .error _ => false

theorem original_bounds_apply_to_a_continuous_sample :
    (law 1000).real {sample | ¬ (
      (∑ i : Fin 1000, observed (1 / 1000) i sample) / 1000 - 51 / 1000 ≤ (1 / 2 : ℝ) ∧
        (1 / 2 : ℝ) ≤ (∑ i : Fin 1000, observed (1 / 1000) i sample) / 1000 + 51 / 1000)} ≤
      (1 / 20 : ℝ) := by
  have applies : BoundedIID.Coverage (requested.parameters 0) := (replay_result_meaning checked).2
  unfold BoundedIID.Coverage at applies
  have result := applies (Ω := Fin 1000 → I) (law 1000)
    (fun i => ideal i) (fun i => observed (1 / 1000) i) (1 / 2)
    (ideal_independent 1000) (fun i => (ideal_measurable i).aemeasurable)
    (fun i => Filter.Eventually.of_forall (fun sample => by
      simpa only [requested, Claim.parameters, claim, parameters, Rat.cast_zero, Rat.cast_one] using
        ideal_support i sample))
    ideal_expectation
    (fun i sample => by
      have exactError := observed_error (offset := (1 / 1000 : ℝ)) (by norm_num) i sample
      simpa only [requested, Claim.parameters, claim, parameters, Rat.cast_div, Rat.cast_one,
        Rat.cast_ofNat] using exactError.le)
  simpa only [requested, Claim.parameters, claim, parameters, Rat.cast_div, Rat.cast_one,
    Rat.cast_ofNat, Nat.cast_ofNat] using result

private def refusal (packet request : String) (caps : Limits := limits) : Option Failure :=
  match replay (raw packet) (raw request) caps with
  | .error failure => some failure
  | .ok _ => none

#guard refusal packetText (requestText.replace "common-expectation/v1" "upper-quantile/v1") ==
  some .requestRejected
#guard refusal (packetText.replace r#""upper": "1/1""# r#""upper": "2/1""#) requestText ==
  some .claimMismatch
#guard refusal packetText (requestText.replace r#""count":1000"# r#""count":999"#) == some .claimMismatch
#guard refusal (packetText.replace r#""degree": 4"# r#""degree": 0"#) requestText == some .invalidWitness
#guard refusal (packetText.replace r#""degree": 4"# r#""degree": 33"#) requestText == some .packetRejected
#guard refusal (packetText.replace r#""51/1000""# r#""1/20""#)
    (requestText.replace r#""51/1000""# r#""1/20""#) == some .invalidWitness
#guard refusal (packetText.replace r#""risk": "1/20""# r#""risk": "1/100""#)
    (requestText.replace r#""risk":"1/20""# r#""risk":"1/100""#) == some .invalidWitness
#guard refusal (packetText.replace r#""lower": "0/1""# r#""lower": "1/1""#)
    (requestText.replace r#""lower":"0/1""# r#""lower":"1/1""#) == some .invalidWitness
#guard refusal (packetText.replace r#""1/1000""# r#""-1/1000""#)
    (requestText.replace r#""1/1000""# r#""-1/1000""#) == some .invalidWitness
#guard refusal packetText (requestText.replace r#""target":"# r#""observed_membership":true,"target":"#) ==
  some .requestRejected
#guard refusal packetText requestText {limits with bytes := 128} == some .requestRejected
#guard refusal (packetText.replace r#""degree": 4"# r#""degree": 4, "degree": 4"#) requestText ==
  some .packetRejected

#print axioms original_bounds_apply_to_a_continuous_sample

end GeoLean.ContinuousBoundedIIDFixture

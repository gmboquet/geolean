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

#print axioms original_bounds_apply_to_a_continuous_sample

end GeoLean.ContinuousBoundedIIDFixture

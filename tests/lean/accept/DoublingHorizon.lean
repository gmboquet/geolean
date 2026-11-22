import GeoLean.Dynamics.DoublingHorizon

namespace GeoLean.DoublingHorizonFixture

open Function MeasureTheory
open GeoLean.Dynamics.DoublingHorizon
open GeoLean.Wire

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private def zeroRequest := include_str "../../fixtures/doubling_horizon/zero-orbit-request.json"
private def zeroPacket := include_str "../../fixtures/doubling_horizon/zero-orbit-packet.json"
private def uniformRequest := include_str "../../fixtures/doubling_horizon/uniform-mean-request.json"
private def uniformPacket := include_str "../../fixtures/doubling_horizon/uniform-mean-packet.json"
private def historyRequest := include_str "../../fixtures/doubling_horizon/quarter-history-request.json"
private def historyPacket := include_str "../../fixtures/doubling_horizon/quarter-history-packet.json"
private def crossingRequest := include_str "../../fixtures/doubling_horizon/first-crossing-request.json"
private def crossingPacket := include_str "../../fixtures/doubling_horizon/first-crossing-packet.json"
private def noHitRequest := include_str "../../fixtures/doubling_horizon/trimmed-no-hit-request.json"
private def noHitPacket := include_str "../../fixtures/doubling_horizon/trimmed-no-hit-packet.json"

private def limits : Limits := {bytes := 2048}
private def maximumSteps := 5
private def raw (source : String) := source.toUTF8.data.toList
private def firstThree : Window := ⟨0, 3⟩
private def fromTwo : Window := ⟨2, 3⟩

private def accepts (requested submitted : String) (target : Target) (report : Report) : Bool :=
  match replay (raw requested) (raw submitted) limits maximumSteps with
  | .ok checked => decide (checked.requested.target = target ∧ checked.packet.report = report)
  | .error _ => false

#guard accepts zeroRequest zeroPacket (.sameInitial 0) (.constantOrbit 0)
#guard accepts uniformRequest uniformPacket .uniformMean (.angularMean (1 / 2))
#guard accepts historyRequest historyPacket (.finiteHistory (1 / 4) firstThree) (.history [1 / 4, 1 / 2, 0])
#guard accepts crossingRequest crossingPacket (.firstCrossing (1 / 4) (1 / 2) firstThree) (.firstHit (some 1))
#guard accepts noHitRequest noHitPacket (.firstCrossing (1 / 4) (1 / 2) fromTwo) (.firstHit none)

theorem zero_orbit_differs_from_uniform_law_mean (step : ℕ) :
    angle (advance^[step] (0 : UnitAddCircle)) ≠ (∫ point, angle point ∂uniform) := by
  rw [zero_trajectory, uniform_angular_mean]
  norm_num

theorem quarter_history_uses_exact_original_orbit :
    (Report.history [1 / 4, 1 / 2, 0]).Sound (.finiteHistory (1 / 4) firstThree) := by
  let target := Target.finiteHistory (1 / 4) firstThree
  have admitted : target.Admissible maximumSteps := by decide +kernel
  have exactValues : target.report = .history [1 / 4, 1 / 2, 0] := by decide +kernel
  rw [← exactValues]
  exact Target.report_sound admitted

theorem original_crossing_is_lost_after_selected_trim :
    firstThree.CrossingSound (1 / 4) (1 / 2) (some 1) ∧
      fromTwo.CrossingSound (1 / 4) (1 / 2) none := by
  have admitted : (1 / 4 : ℚ) ∈ Set.Ico 0 1 := by norm_num [Set.mem_Ico]
  have first : firstThree.firstCrossing (1 / 4) (1 / 2) = some 1 := by decide +kernel
  have trimmed : fromTwo.firstCrossing (1 / 4) (1 / 2) = none := by decide +kernel
  exact ⟨first ▸ firstThree.firstCrossing_sound admitted (1 / 2),
    trimmed ▸ fromTwo.firstCrossing_sound admitted (1 / 2)⟩

#print axioms zero_orbit_differs_from_uniform_law_mean
#print axioms quarter_history_uses_exact_original_orbit
#print axioms original_crossing_is_lost_after_selected_trim

end GeoLean.DoublingHorizonFixture

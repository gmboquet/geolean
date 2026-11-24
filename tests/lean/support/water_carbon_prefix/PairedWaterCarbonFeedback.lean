import GeoLean.Coupling.WaterCarbonFeedback
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

namespace GeoLean.WaterCarbonFeedbackFixture

open GeoLean.Coupling.WaterCarbonFeedback
open GeoLean.Validation.SharedSystematicConsistency (realBand)
open Set
open scoped BigOperators

private def baseline : Endpoint (Fin 2) :=
  ⟨(10, 11), fun channel => if channel.val = 0 then 4 else 7⟩

private def changed : Endpoint (Fin 2) :=
  ⟨(14, 16), fun channel => if channel.val = 0 then 4 else 5⟩

private def altered : Endpoint (Fin 2) :=
  {changed with loading := fun channel => if channel.val = 0 then 5 else changed.loading channel}

private def extreme (channel : Fin 2) : ℝ := if channel.val = 0 then -1 else 1

theorem shared_channel_cancels :
    pairedRadius baseline changed = 2 ∧ pairedBand baseline changed = (1, 8) := by
  decide +kernel

theorem adopted_pair_uses_one_shared_basis {before after : ℝ}
    (beforeEnclosed : before ∈ realBand baseline.reading)
    (afterEnclosed : after ∈ realBand changed.reading)
    (shared : Fin 2 → ℝ) (normalized : ∀ channel, |shared channel| ≤ 1) :
    changed.realized after shared - baseline.realized before shared ∈ realBand (1, 8) := by
  rw [← shared_channel_cancels.2]
  exact pairedBand_sound baseline changed beforeEnclosed afterEnclosed shared normalized

theorem changing_one_loading_invalidates_stale_band :
    (11 : ℝ) ∈ realBand baseline.reading ∧
    (14 : ℝ) ∈ realBand altered.reading ∧
    (∀ channel, |extreme channel| ≤ 1) ∧
    pairedBand baseline altered = (0, 9) ∧
    altered.realized 14 extreme - baseline.realized 11 extreme = 0 ∧
    altered.realized 14 extreme - baseline.realized 11 extreme ∉ realBand (1, 8) := by
  have calibration : altered.realized 14 extreme - baseline.realized 11 extreme = 0 := by
    norm_num [Endpoint.realized, altered, baseline, changed, extreme, Fin.sum_univ_two]
  have beforeEnclosed : (11 : ℝ) ∈ realBand baseline.reading := by
    norm_num [realBand, baseline]
  have afterEnclosed : (14 : ℝ) ∈ realBand altered.reading := by
    norm_num [realBand, altered, changed]
  have normalized : ∀ channel, |extreme channel| ≤ 1 := by
    intro channel
    by_cases first : channel.val = 0 <;> simp [extreme, first]
  refine ⟨beforeEnclosed, afterEnclosed, normalized, by decide +kernel, calibration, ?_⟩
  rw [calibration]
  norm_num [realBand]

#print axioms GeoLean.Coupling.WaterCarbonFeedback.realized_difference
#print axioms GeoLean.Coupling.WaterCarbonFeedback.pairedBand_sound
#print axioms shared_channel_cancels
#print axioms adopted_pair_uses_one_shared_basis
#print axioms changing_one_loading_invalidates_stale_band

end GeoLean.WaterCarbonFeedbackFixture

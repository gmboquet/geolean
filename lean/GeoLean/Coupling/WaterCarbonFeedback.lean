import GeoLean.Validation.SharedSystematicConsistency
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Ring

/-! A paired Water–Carbon endpoint comparison on an adopted calibration basis.
The endpoints use one realized coordinate per shared channel. Original episode,
instrument and registration correspondence are premises of this projection. -/
namespace GeoLean.Coupling.WaterCarbonFeedback

open GeoLean.Validation.SharedSystematicConsistency (Band realBand)
open Set
open scoped BigOperators

variable {Channel : Type*} [Fintype Channel]

structure Endpoint (Channel : Type*) where
  reading : Band
  loading : Channel → ℚ

def Endpoint.realized (episode : Endpoint Channel) (reading : ℝ) (shared : Channel → ℝ) : ℝ :=
  reading + ∑ channel, shared channel * episode.loading channel

/-- Subtract the signed loadings before budgeting their magnitudes. -/
def pairedRadius (baseline changed : Endpoint Channel) : ℚ :=
  ∑ channel, |changed.loading channel - baseline.loading channel|

def pairedBand (baseline changed : Endpoint Channel) : Band :=
  (changed.reading.1 - baseline.reading.2 - pairedRadius baseline changed,
   changed.reading.2 - baseline.reading.1 + pairedRadius baseline changed)

theorem realized_difference (baseline changed : Endpoint Channel)
    (before after : ℝ) (shared : Channel → ℝ) :
    changed.realized after shared - baseline.realized before shared =
      after - before + ∑ channel, shared channel *
        ((changed.loading channel : ℝ) - baseline.loading channel) := by
  simp only [Endpoint.realized, mul_sub, Finset.sum_sub_distrib]
  ring

theorem pairedBand_sound (baseline changed : Endpoint Channel) {before after : ℝ}
    (beforeEnclosed : before ∈ realBand baseline.reading)
    (afterEnclosed : after ∈ realBand changed.reading)
    (shared : Channel → ℝ) (normalized : ∀ channel, |shared channel| ≤ 1) :
    changed.realized after shared - baseline.realized before shared ∈
      realBand (pairedBand baseline changed) := by
  let shift : ℝ := ∑ channel, shared channel *
    ((changed.loading channel : ℝ) - baseline.loading channel)
  have shiftBound : |shift| ≤ (pairedRadius baseline changed : ℝ) := by
    calc
      |shift| ≤ ∑ channel, |shared channel *
          ((changed.loading channel : ℝ) - baseline.loading channel)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ channel, |(changed.loading channel : ℝ) - baseline.loading channel| := by
        apply Finset.sum_le_sum
        intro channel _
        rw [abs_mul]
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (normalized channel)
            (abs_nonneg ((changed.loading channel : ℝ) - baseline.loading channel))
      _ = _ := by simp only [pairedRadius, Rat.cast_sum, Rat.cast_abs, Rat.cast_sub]
  have lower := (abs_le.mp shiftBound).1
  have upper := (abs_le.mp shiftBound).2
  rw [realized_difference]
  change after - before + shift ∈ realBand (pairedBand baseline changed)
  simp only [realBand, mem_Icc] at beforeEnclosed afterEnclosed
  simp only [realBand, pairedBand, mem_Icc, Rat.cast_sub, Rat.cast_add]
  exact ⟨by linarith [beforeEnclosed.2, afterEnclosed.1],
    by linarith [beforeEnclosed.1, afterEnclosed.2]⟩

end GeoLean.Coupling.WaterCarbonFeedback

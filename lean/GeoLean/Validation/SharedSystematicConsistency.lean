import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith

/-! An original reading constrains a signed shared additive bias. Each
reading has its own admissible residual interval. -/
namespace GeoLean.Validation.SharedSystematicConsistency

open Set

abbrev Band := ℚ × ℚ

structure Reading where
  modeled : ℚ
  measured : Band
  residual : Band
  deriving DecidableEq

def Reading.Valid (reading : Reading) : Prop :=
  reading.measured.1 ≤ reading.measured.2 ∧ reading.residual.1 ≤ reading.residual.2

instance (reading : Reading) : Decidable reading.Valid := by
  unfold Reading.Valid
  infer_instance

def realBand (band : Band) : Set ℝ := Icc (band.1 : ℝ) (band.2 : ℝ)

def Reading.permitted (reading : Reading) : Band :=
  (reading.measured.1 - reading.modeled - reading.residual.2,
    reading.measured.2 - reading.modeled - reading.residual.1)

def Reading.Supports (reading : Reading) (bias : ℝ) : Prop :=
  ∃ error ∈ realBand reading.residual, (reading.modeled : ℝ) + bias + error ∈ realBand reading.measured

/-- Projection onto the shared bias keeps the original sign, separately
bounded residual and both endpoints of a censored or exact observation. -/
theorem Reading.permitted_iff {reading : Reading} (valid : reading.Valid) (bias : ℝ) :
    bias ∈ realBand reading.permitted ↔ reading.Supports bias := by
  have measuredOrdered : (reading.measured.1 : ℝ) ≤ reading.measured.2 := by exact_mod_cast valid.1
  have residualOrdered : (reading.residual.1 : ℝ) ≤ reading.residual.2 := by exact_mod_cast valid.2
  simp only [realBand, Reading.permitted, Reading.Supports, mem_Icc, Rat.cast_sub]
  constructor
  · rintro ⟨biasLower, biasUpper⟩
    let needed := (reading.measured.1 : ℝ) - reading.modeled - bias
    let error := max (reading.residual.1 : ℝ) needed
    have lower : (reading.residual.1 : ℝ) ≤ error := le_max_left _ _
    have upper : error ≤ (reading.residual.2 : ℝ) :=
      max_le residualOrdered (by dsimp [needed]; linarith)
    have measuredLower : (reading.measured.1 : ℝ) ≤ (reading.modeled : ℝ) + bias + error := by
      have necessary : needed ≤ error := le_max_right _ _
      dsimp [needed] at necessary
      linarith
    have measuredUpper : (reading.modeled : ℝ) + bias + error ≤ reading.measured.2 := by
      have allowed : error ≤ (reading.measured.2 : ℝ) - reading.modeled - bias :=
        max_le (by linarith) (by dsimp [needed]; linarith)
      linarith
    exact ⟨error, ⟨lower, upper⟩, ⟨measuredLower, measuredUpper⟩⟩
  · rintro ⟨error, ⟨residualLower, residualUpper⟩, ⟨measuredLower, measuredUpper⟩⟩
    exact ⟨by linarith, by linarith⟩

theorem Reading.permitted_ordered {reading : Reading} (valid : reading.Valid) :
    reading.permitted.1 ≤ reading.permitted.2 := by
  exact sub_le_sub (sub_le_sub_right valid.1 _) valid.2

#print axioms Reading.permitted_iff
#print axioms Reading.permitted_ordered

end GeoLean.Validation.SharedSystematicConsistency

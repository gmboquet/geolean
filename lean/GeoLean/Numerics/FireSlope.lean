import Mathlib.Tactic

namespace GeoLean.Numerics.FireSlope

/-- Receiver storage, drainage and runoff partition the same water. -/
theorem pulse_water (opening drain rain runoff : ℚ) :
    (opening - drain + (rain - runoff)) + drain + runoff = opening + rain := by ring

/-- Release and channel entrainment are different sources. Internal transfer
    from the slope cancels even if the obstruction catches all mobile solids. -/
theorem corridor (release slide scour passed basin : ℚ) :
    (release - slide + (slide + scour) - passed) + basin + (passed - basin) =
      release + scour := by ring

theorem finite_scour {stock demand : ℚ} (hs : 0 ≤ stock) (hd : 0 ≤ demand) :
    0 ≤ stock - min stock demand ∧ stock - min stock demand ≤ stock := by
  exact ⟨sub_nonneg.mpr (min_le_left _ _), sub_le_self _ (le_min hs hd)⟩

/-- Same rainfall, same opening storage. Less entry keeps effective strength
    higher on the unclipped branch and cannot reduce runoff. -/
theorem split_response {rain opening a b gain friction normal shear c : ℚ}
    (h : a ≤ b) (hg : 0 ≤ gain) (hf : 0 ≤ friction) :
    rain - b ≤ rain - a ∧
    c + friction * (normal - gain * (opening + b)) - shear ≤
    c + friction * (normal - gain * (opening + a)) - shear := by
  have t := mul_nonneg (mul_nonneg hf hg) (sub_nonneg.mpr h)
  constructor <;> linarith

/-- Exact development example. Depths in millimetres, pressures in Pa.
    A zero margin is assigned to the failed branch. -/
theorem first_pulse :
    (200 + 3/5 * (10000 - 100 * (4 + 16)) - 5000 : ℚ) = 0 ∧
    (200 + 3/5 * (10000 - 100 * (4 + 4)) - 5000 : ℚ) = 720 ∧
    (200 + 3/5 * (10000 - 100 * (4 + 2 * 6)) - 5000 : ℚ) = 240 := by
  norm_num

theorem far_crossing :
    (2 * (20 - 6 - 10) - 2 : ℚ) / (1/10) < 80 ∧
    (80 : ℚ) ≤ (2 * (20 - 4 - 10) - 2) / (1/10) ∧
    (20 * (1/2) - 2 : ℚ) / (1/10) = 80 := by
  norm_num

theorem paired_reversal :
    (0 - 0 : ℚ)^2 < (1 - 0 : ℚ)^2 ∧
    (1 - 1 : ℚ)^2 < (1/2 - 1 : ℚ)^2 := by norm_num

/-- All admissible event and receipt times must meet the lead floor. -/
theorem delivered_lead {early event received latest required : ℚ}
    (he : early ≤ event) (hr : received ≤ latest) (h : required ≤ early - latest) :
    required ≤ event - received := by linarith

end GeoLean.Numerics.FireSlope

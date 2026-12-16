import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! Shared temperature and precipitation premises for a clipped phase law. -/

namespace GeoLean.Numerics.PrecipitationPhase

open scoped BigOperators

def solid (cold warm temp : ℝ) : ℝ := max 0 (min 1 ((warm - temp) / (warm - cold)))

theorem solid_antitone {cold warm low high : ℝ} (thresholds : cold < warm) (temperature : low ≤ high) :
    solid cold warm high ≤ solid cold warm low := by
  unfold solid
  exact max_le_max le_rfl (min_le_min le_rfl
    (div_le_div_of_nonneg_right (sub_le_sub_left temperature warm) (sub_pos.mpr thresholds).le))

/-- A single temperature must satisfy the signed cone from both ends. -/
theorem two_anchor_temperature_bound
    {leftLow leftHigh rightLow rightHigh left right actual rate elapsed duration : ℝ}
    (leftBand : leftLow ≤ left ∧ left ≤ leftHigh) (rightBand : rightLow ≤ right ∧ right ≤ rightHigh)
    (leftSlew : |actual - left| ≤ rate * elapsed)
    (rightSlew : |actual - right| ≤ rate * (duration - elapsed)) :
    max (leftLow - rate * elapsed) (rightLow - rate * (duration - elapsed)) ≤ actual ∧
      actual ≤ min (leftHigh + rate * elapsed) (rightHigh + rate * (duration - elapsed)) := by
  have l := abs_le.mp leftSlew
  have r := abs_le.mp rightSlew
  exact ⟨max_le (by linarith only [l.1, leftBand.1]) (by linarith only [r.1, rightBand.1]),
    le_min (by linarith only [l.2, leftBand.2]) (by linarith only [r.2, rightBand.2])⟩

/-- A precipitation cap supplies the exact lower-tail certificate at any
cutoff phase. With a fixed phase bin order the tight certificate is at the
bin containing the last unit of allotted precipitation. -/
theorem bounded_phase_mass_lower {ι : Type*} (pieces : Finset ι)
    (precip capacity phase : ι → ℝ) (cutoff : ℝ)
    (lower : ∀ i ∈ pieces, 0 ≤ precip i) (upper : ∀ i ∈ pieces, precip i ≤ capacity i) :
    cutoff * (∑ i ∈ pieces, precip i) - (∑ i ∈ pieces, capacity i * max 0 (cutoff - phase i)) ≤
      ∑ i ∈ pieces, phase i * precip i := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have part := mul_le_mul_of_nonneg_left (le_max_right 0 (cutoff - phase i)) (lower i hi)
  have budget := mul_le_mul_of_nonneg_right (upper i hi) (le_max_left 0 (cutoff - phase i))
  nlinarith only [part, budget]

end GeoLean.Numerics.PrecipitationPhase

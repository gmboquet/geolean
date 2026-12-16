import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Conditional inventory bounds. No identification of a measured flow from a single level. -/
namespace GeoLean.Numerics.StoragePartition

noncomputable def stage (initial area duration supply lossFraction : ℝ) : ℝ :=
  initial + duration * supply * (1 - lossFraction) / area

/-- At fixed supply a second split reduces removal under the bounded-fraction premise. -/
theorem order {initial area duration supply f : ℝ}
    (ha : 0 < area) (ht : 0 ≤ duration) (hq : 0 ≤ supply)
    (lo : 0 ≤ f) (hi : f ≤ 1) :
    stage initial area duration supply f ≤ stage initial area duration supply (f*f) := by
  unfold stage
  have hf : f*f ≤ f := by nlinarith
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hf 1) (mul_nonneg ht hq)) ha.le)

/-- Only the retained rate is observed if duration, opening and area are fixed. -/
theorem confounded (initial area duration q r p s : ℝ)
    (same : q * (1 - p) = r * (1 - s)) :
    stage initial area duration q p = stage initial area duration r s := by
  unfold stage
  rw [mul_assoc duration q, mul_assoc duration r, same]

/-- Independent transfer evidence must reject at least one admissible rate to separate the laws. -/
theorem inferred_rate {initial final area duration p : ℝ}
    (ha : 0 < area) (ht : 0 < duration) (hp : p < 1) :
    stage initial area duration ((final - initial) * area / (duration * (1 - p))) p = final := by
  have hn : 0 < 1 - p := sub_pos.mpr hp
  unfold stage
  field_simp
  <;> ring

/-- A net transfer enclosure, in volume, induces a signed level enclosure. -/
theorem transfer_error {initial area duration q p volume lower upper : ℝ}
    (ha : 0 < area) (lo : lower ≤ volume - duration*q*(1-p))
    (hi : volume - duration*q*(1-p) ≤ upper) :
    stage initial area duration q p + lower/area ≤ initial + volume/area ∧
    initial + volume/area ≤ stage initial area duration q p + upper/area := by
  unfold stage
  constructor
  · rw [add_assoc, ← add_div]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) ha.le)
  · rw [add_assoc initial (_ / area) (upper / area), ← add_div]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) ha.le)

/-- Independent lower and upper margins respect the inclusive trigger. -/
theorem robust_split {old new threshold x y e₁ e₂ : ℝ}
    (low : x ≤ old + e₁) (high : new - e₂ ≤ y)
    (strict : e₁ < threshold - old) (closed : e₂ ≤ new - threshold) :
    x < threshold ∧ threshold ≤ y := by
  constructor <;> linarith

end GeoLean.Numerics.StoragePartition

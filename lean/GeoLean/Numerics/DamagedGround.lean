import Mathlib.Tactic

namespace GeoLean.Numerics.DamagedGround

def pressure (s d k h p : ℚ) := (s*p+k*h)/(s+d+k)

theorem balance (s d k h p : ℚ) (hden : 0 < s+d+k) :
    s * (pressure s d k h p - p) =
    k * (h - pressure s d k h p) - d * pressure s d k h p := by
  unfold pressure
  field_simp
  <;> ring

theorem gradient (s d k j h p : ℚ) (hk : 0 < s+d+k) (hj : 0 < s+d+j) :
    (pressure s d j h p - pressure s d k h p) * (s+d+k) * (s+d+j) =
      (j-k) * ((s+d)*h-s*p) := by
  unfold pressure
  field_simp
  <;> ring

theorem drained (s d k j h p : ℚ) (hk : 0 < s+d+k) (hj : 0 < s+d+j)
    (hjk : k < j) (hp : (s+d)*h < s*p) :
    pressure s d j h p < pressure s d k h p := by
  have neg := mul_neg_of_pos_of_neg (sub_pos.mpr hjk) (sub_neg.mpr hp)
  rw [← gradient s d k j h p hk hj] at neg
  by_contra! hle
  exact (not_lt_of_ge (mul_nonneg (mul_nonneg (sub_nonneg.mpr hle) hk.le) hj.le)) neg

theorem guarantee (first last received required : ℚ) (h : first ≤ last) :
    (∀ t : ℚ, first ≤ t → t ≤ last → required ≤ t-received) ↔
      required ≤ first-received := by
  constructor
  · exact fun q => q first le_rfl h
  · intro q t ht _
    linarith

end GeoLean.Numerics.DamagedGround

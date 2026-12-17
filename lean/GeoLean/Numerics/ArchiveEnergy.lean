import Mathlib.Tactic

namespace GeoLean.Numerics.ArchiveEnergy

theorem available (s u a b : ℚ) (h : u ≤ a) (hu : s ≤ u) (ha : a ≤ b) :
    0 ≤ a-u ∧ a-u ≤ b-s := by constructor <;> linarith

theorem impossible (u a d r t : ℚ) (hu : a < u) (hd : 0 < d)
    (hr : u ≤ r) (ht : t ≤ a) : d*t < d*r :=
  mul_lt_mul_of_pos_left (lt_of_le_of_lt ht (lt_of_lt_of_le hu hr)) hd

theorem interval_conflict (x a b : ℚ) (ha : x ≤ a) (hb : b ≤ x)
    (h : a < b) : False := by linarith

theorem common_history (x e a b : ℚ) (ha : |x-a| ≤ e) (hb : |x-b| ≤ e) :
    |a-b| ≤ 2*e := by
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith

theorem finite_record (t u v : ℚ) (h : u ≤ t) (hv : t < v) :
    u < v := lt_of_le_of_lt h hv

end GeoLean.Numerics.ArchiveEnergy

import Mathlib.Tactic

namespace GeoLean.Numerics.CorridorBounds

/-- Reach at equality is wet. A positive station distance excludes the
    zero-runout branch even if no sediment exits the obstruction. -/
theorem wet_iff {m barrier section d : ℚ} (ha : 0 < section) (hd : 0 < d) :
    d ≤ max (m - barrier) 0 / section ↔ barrier + section * d ≤ m := by
  rw [le_div_iff₀ ha, le_max_iff]
  have hp : 0 < d * section := mul_pos hd ha
  rw [or_iff_left (not_le_of_gt hp)]
  constructor <;> intro h <;> linarith

theorem bounds {b s d bl bh sl sh : ℚ} (hd : 0 ≤ d)
    (hb : bl ≤ b ∧ b ≤ bh) (hs : sl ≤ s ∧ s ≤ sh) :
    bl + sl*d ≤ b + s*d ∧ b + s*d ≤ bh + sh*d :=
  ⟨add_le_add hb.1 (mul_le_mul_of_nonneg_right hs.1 hd),
   add_le_add hb.2 (mul_le_mul_of_nonneg_right hs.2 hd)⟩

/-- Between consecutive distinct supplies the right limit agrees
    exactly with every inclusive threshold up to the next supply. -/
theorem right_limit {m v t : ℚ} (h : v < t) (gap : m ≤ v ∨ t ≤ m) :
    (v < m ↔ t ≤ m) := by
  constructor
  · intro hv
    exact gap.resolve_left (not_le_of_gt hv)
  · exact fun ht => lt_of_lt_of_le h ht

def wetLoss (q : ℚ) : ℚ := (q - 1)^2

theorem far_site :
    (1 + 9/100 * 80 : ℚ) = 41/5 ∧ (3 + 11/100 * 80 : ℚ) = 59/5 ∧
    (1 + 8/100 * 80 : ℚ) = 37/5 ∧ (3 + 12/100 * 80 : ℚ) = 63/5 := by
  norm_num

/-- Every threshold in the narrower interval puts exactly one revised
    member at the crossing. The tied parent paths change together. -/
theorem paired_wet {v : ℚ} (lo : 41/5 ≤ v) (hi : v ≤ 59/5) :
    wetLoss (((if v ≤ 8 then 1 else 0) + (if v ≤ 12 then 1 else 0)) / 2) -
      wetLoss (if v ≤ 10 then 1 else 0) =
      (if v ≤ 10 then 1/4 else -(3/4)) := by
  have h8 : ¬v ≤ 8 := by linarith
  have h12 : v ≤ 12 := by linarith
  by_cases h : v ≤ 10 <;> norm_num [h8, h12, h, wetLoss]

end GeoLean.Numerics.CorridorBounds

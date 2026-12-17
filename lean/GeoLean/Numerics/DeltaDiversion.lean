import Mathlib.Tactic

namespace GeoLean.Numerics.DeltaDiversion

/-- Two branch retentions and export close against one incoming dry mass. -/
theorem split (m f a b x y : ℚ) :
    (m*f*a-x) + (m*(1-f)*b-y) + (m*f-m*f*a+x) + (m*(1-f)-m*(1-f)*b+y) = m := by ring

theorem diversion_tradeoff {m old new a b : ℚ} (hm : 0 < m) (h : old < new) (ha : 0 < a) (hb : a < b) :
    m*old*a < m*new*a ∧
    m*new*a + m*(1-new)*b < m*old*a + m*(1-old)*b := by
  have gain := mul_pos (mul_pos hm (sub_pos.mpr h)) ha
  have loss := mul_pos (mul_pos hm (sub_pos.mpr h)) (sub_pos.mpr hb)
  constructor <;> linarith

/-- Positive accretion raises the survey surface but not a deep monument. -/
theorem relative_level (ocean accretion shallow deep : ℚ) :
    ocean - (accretion - shallow - deep) = (ocean - (-deep)) + shallow - accretion := by ring

theorem shared_offset (surface water tie : ℚ) :
    (surface + tie) - (water + tie) = surface - water := by ring

theorem unmatched_offset (surface water threshold : ℚ) :
    ∃ low high : ℚ, surface + low - water < threshold ∧ threshold < surface + high - water := by
  refine ⟨threshold - surface + water - 1, threshold - surface + water + 1, ?_, ?_⟩ <;> linarith

theorem paired_change (a b c d shared : ℚ) :
    ((b + shared) - a) - ((d + shared) - c) = (b-a) - (d-c) := by ring

theorem area_loss :
    (12 + 5 - 8 + 8 - 8 : ℚ) ≥ 5 ∧ (12 + 5 - 8 + 2 - 8 : ℚ) < 5 ∧
    (12 + 5 - 8 + 5 - 8 : ℚ) ≥ 5 := by norm_num

end GeoLean.Numerics.DeltaDiversion

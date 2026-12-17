import Mathlib.Tactic

namespace GeoLean.Numerics.SupplyContrast

theorem release_bounds (a b k : ℚ) (ha : 0 ≤ a) (hu : a ≤ 1)
    (hb : 0 ≤ b) (hv : b ≤ 1) (hk : 0 ≤ k) (hw : k ≤ 1) :
    0 ≤ a+(1-a)*b*k ∧ a+(1-a)*b*k ≤ 1 := by
  have hp : 0 ≤ (1-a)*b := mul_nonneg (sub_nonneg.mpr hu) hb
  have hq : (1-a)*b ≤ 1-a := by nlinarith
  constructor
  · exact add_nonneg ha (mul_nonneg hp hk)
  · nlinarith

theorem carry (opening a b f g : ℚ) :
    opening + a + b - (opening-f-g) - (a+f) - (b+g) = 0 := by ring

theorem missing (events unknown extra n : ℚ) (hn : 0 < n)
    (hl : 0 ≤ extra) (hh : extra ≤ unknown) :
    events/n ≤ (events+extra)/n ∧ (events+extra)/n ≤ (events+unknown)/n := by
  constructor <;> apply (div_le_div_iff_of_pos_right hn).2 <;> linarith

theorem selected_example :
    (10:ℚ)/80-20/100 < 0 ∧
    (10:ℚ)/100-20/100-2/100 = -12/100 ∧
    (30:ℚ)/100-20/100+2/100 = 12/100 := by norm_num

end GeoLean.Numerics.SupplyContrast

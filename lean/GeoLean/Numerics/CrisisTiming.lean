import Mathlib.Tactic

namespace GeoLean.Numerics.CrisisTiming

theorem interval_lag (l r x a b d : ℚ) (hl : l ≤ x) (hr : x ≤ r)
    (ha : a ≤ d) (hb : d ≤ b) :
    l-b ≤ x-d ∧ x-d ≤ r-a := by constructor <;> linarith

theorem origin_witness (l r x a b t : ℚ)
    (hl : l ≤ x) (hr : x ≤ r) (ha : a ≤ x+t) (hb : x+t ≤ b) :
    max l (a-t) ≤ min r (b-t) := by
  exact le_trans (max_le hl (by linarith : a-t ≤ x)) (le_min hr (by linarith : x ≤ b-t))

theorem survival_response (severity exposure resistance trait m n : ℚ) :
    (1-severity*exposure*(1-resistance*trait*n)) -
    (1-severity*exposure*(1-resistance*trait*m)) =
    severity*exposure*resistance*trait*(n-m) := by ring

theorem order_at_contact (a b c : ℚ) (ha : a ≤ b) (hb : b ≤ c) :
    ¬ (∀ x y : ℚ, a ≤ x → x ≤ b → b ≤ y → y ≤ c → x < y) := by
  intro h
  exact lt_irrefl b (h b b ha le_rfl le_rfl hb)

theorem missed_preservation (s t : ℚ) : s*0 = t*0 := by ring

end GeoLean.Numerics.CrisisTiming

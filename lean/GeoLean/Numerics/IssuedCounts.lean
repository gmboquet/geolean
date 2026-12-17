import Mathlib.Tactic

namespace GeoLean.Numerics.IssuedCounts

def occupied (m : ℚ) := m / (1+m)

theorem interior {m : ℚ} (h : 0 < m) :
    0 < occupied m ∧ occupied m < 1 := by
  unfold occupied
  constructor
  · positivity
  · apply (div_lt_one (by linarith : 0 < 1 + m)).2
    linarith

theorem partition (p q : ℚ) :
    (1-p)*(1-q)+p*(1-q)+(1-p)*q+p*q = 1 := by ring

theorem truncated_mass (q : ℚ) (k : ℕ) :
    (1-q)*q^k + q^(k+1) = q^k := by rw [pow_succ]; ring

theorem count_recursion {m : ℚ} (h : 0 < m) :
    occupied m * (1+m) = m := by
  unfold occupied
  exact div_mul_cancel₀ _ (by positivity)

theorem correction {m c : ℚ} (hm : 0 < m) (hc : 0 < c) (h : c < 1) :
    occupied m < occupied (m/c) := by
  have hm' : m < m/c := (lt_div_iff₀ hc).2 (by nlinarith)
  unfold occupied
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  linarith

theorem event_gain_quiet_harm {x y : ℚ} (hx : 0 < x) (h : x < y) (hy : y < 1) :
    (1-y)^2 < (1-x)^2 ∧ x^2 < y^2 := by
  constructor
  · nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 2-x-y by linarith)]
  · nlinarith [mul_pos (sub_pos.mpr h) (show 0 < y+x by linarith)]

theorem quiet_abstention (committed missed : ℚ) (h : 0 ≤ missed) :
    committed ≤ committed + missed := by linarith

end GeoLean.Numerics.IssuedCounts

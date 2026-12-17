import Mathlib.Tactic

namespace GeoLean.Numerics.AquiferMemory

theorem layers (a b recharge managed lateral base p q exchange : ℚ) :
    (a+recharge-base-p-exchange)+(b+managed+lateral-q+exchange) =
      a+b+recharge+managed+lateral-p-q-base := by ring

theorem elastic_decay {a v : ℚ} (ha : 0 ≤ a) (hb : a ≤ 1) (hv : 0 ≤ v) :
    0 ≤ (1-a)*v ∧ (1-a)*v ≤ v := by
  exact ⟨mul_nonneg (sub_nonneg.mpr hb) hv, mul_le_of_le_one_left hv (sub_le_self _ ha)⟩

theorem same_early (d : ℚ) :
    5/100*d + 5/100*d = 1/2*(2/10)*d ∧
    5/100*d = 1/2*(1/2*(2/10)*d) := by constructor <;> ring

theorem late_distinction {d : ℚ} (hd : 0 < d) :
    1/2*(1/2*(1/2*(2/10)*d)) < 5/100*d := by linarith

theorem project_los {a : ℚ} (ha : a ≠ 0) (v h : ℚ) :
    (a*v+h-h)/a = v := by
  rw [add_sub_cancel_right, mul_comm, mul_div_cancel_right₀ _ ha]

theorem flow_tradeoff :
    (5 + 3 + 5 : ℚ) - (5 + 1 + 27/10) = 43/10 ∧
    (20:ℚ) < 30 ∧ (30:ℚ) < 40 := by norm_num

end GeoLean.Numerics.AquiferMemory

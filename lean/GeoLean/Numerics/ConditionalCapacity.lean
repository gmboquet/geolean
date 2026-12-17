import Mathlib.Tactic

namespace GeoLean.Numerics.ConditionalCapacity

theorem static_load (load area arm moment stress : ℚ)
    (ha : 0 < area) (hm : 0 < moment) (hr : 0 < arm) :
    load * arm / (area * moment) ≤ stress ↔
      load ≤ area * stress * moment / arm := by
  rw [div_le_iff₀ (mul_pos ha hm), le_div_iff₀ hr]
  ring_nf

theorem shared_work (available gait first second share : ℚ)
    (ha : first ≤ (available - gait) * share)
    (hb : second ≤ (available - gait) * (1 - share)) :
    gait + first + second ≤ available := by linarith

theorem stock_heat (opening a b f g used total : ℚ) :
    opening + a + b - (opening + a*f + b*g - total) -
      a*(1-f) - b*(1-g) - used - (total-used) = 0 := by ring

theorem different_edges (a b : ℚ) (hne : a ≠ b) :
    a+b = b+a ∧ (a,b) ≠ (b,a) := by
  exact ⟨add_comm _ _, fun h => hne (congrArg Prod.fst h)⟩

theorem exposed_loss : ((1:ℚ)/100+1)/2 > 1/4 := by norm_num

end GeoLean.Numerics.ConditionalCapacity

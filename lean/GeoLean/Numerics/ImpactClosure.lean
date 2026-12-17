import Mathlib.Tactic

namespace GeoLean.Numerics.ImpactClosure

theorem limited (e cost : ℚ) (he : 0 ≤ e) (hc : 0 < cost) :
    0 ≤ e/(cost+e) ∧ e/(cost+e) < 1 ∧ cost*(e/(cost+e)) ≤ e := by
  have hd : 0 < cost+e := by linarith
  refine ⟨div_nonneg he hd.le, (div_lt_one hd).mpr (by linarith), ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ hd]
  nlinarith [sq_nonneg e]

theorem spin_exchange (initial ejecta disk satellite transfer drain : ℚ) :
    (initial-disk-ejecta+disk-satellite-transfer-drain) +
      (satellite+transfer) = initial-ejecta-drain := by ring

theorem infeasible (j : ℚ) (lo : 79/10 ≤ j) (h : j = 10-2-1/2) :
    False := by linarith

theorem isotope (a b t : ℚ) :
    (1-t)*a+t*b = a+t*(b-a) := by ring

theorem material (gas sulfate convert deposit : ℚ) :
    gas + sulfate = (gas-convert)+(sulfate+convert-deposit)+deposit := by ring

end GeoLean.Numerics.ImpactClosure

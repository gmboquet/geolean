import Mathlib.Tactic

namespace GeoLean.Numerics.TippingExposure

theorem missing_complement (p u : ℚ) :
    (1-p)-(1-p-u) = u := by ring

theorem event_gain :
    (1-(0:ℚ))^2-(1-3/4)^2 = 15/16 := by norm_num

theorem common_driver (x y : ℚ) (h : x = y) : ¬ (y < x) := by linarith

theorem support_margin (positive rival slack : ℚ)
    (a : 0 ≤ slack) (b : rival+slack < positive) : rival < positive := by linarith

end GeoLean.Numerics.TippingExposure

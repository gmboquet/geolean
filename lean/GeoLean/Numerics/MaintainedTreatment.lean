import Mathlib.Tactic

namespace GeoLean.Numerics.MaintainedTreatment

theorem service_decay (life t u : ℚ) (hl : 0 < life) (ht : 0 ≤ t) (hu : t ≤ u) :
    life / (life+u) ≤ life / (life+t) := by
  exact div_le_div_of_nonneg_left hl.le (by linarith) (by linarith)

theorem common_offset (a b c d e : ℚ) :
    ((a+e)-(b+e))-((c+e)-(d+e)) = (a-b)-(c-d) := by ring

theorem shifted_control (s : ℚ) (hl : 0 ≤ s) (hu : s ≤ 4) :
    0 ≤ ((12-s)-10)-(8-10) ∧ ((12-s)-10)-(8-10) ≤ 4 := by constructor <;> linarith

theorem water_step (soil aquifer add runoff evap recharge pump : ℚ) :
    (soil+add-runoff-evap-recharge)+(aquifer+recharge-pump)+pump+evap+runoff =
      soil+aquifer+add := by ring

theorem delay (v : ℚ) : (0+v+0)-(v+0+0) = 0 := by ring

theorem residue (f r z : ℚ) : f-f*r*z+f*r*z = f := by ring

end GeoLean.Numerics.MaintainedTreatment

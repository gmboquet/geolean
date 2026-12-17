import Mathlib.Tactic

namespace GeoLean.Numerics.KarstReceivers

theorem no_duplicate_mass (a b r : ℚ) :
    (a+r*b)+(1-r)*b = a+b := by ring

theorem same_total (a b r s : ℚ) :
    (a+r*b)+(1-r)*b = (a+s*b)+(1-s)*b := by ring

theorem rate_partition :
    ((3:ℚ)/2)^3/2 = 27/16 ∧ 8-2*((3:ℚ)/2)^3 = 5/4 := by norm_num

theorem net_gas_ambiguity (v c b d : ℚ) :
    v+c+b = (v+d)+c+(b-d) := by ring

end GeoLean.Numerics.KarstReceivers

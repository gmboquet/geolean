import Mathlib.Tactic

namespace GeoLean.Numerics.MountainHistory

theorem transfer (detached opening sent diverted : ℚ) :
    (opening + detached - sent) + (sent - diverted) + diverted = opening + detached := by ring

theorem feasible_store {opening detached share : ℚ} (ho : 0 ≤ opening)
    (hd : 0 ≤ detached) (hs : share ≤ 1) :
    0 ≤ opening + detached - share*(opening+detached) := by
  exact sub_nonneg.mpr (mul_le_of_le_one_left (add_nonneg ho hd) hs)

/-- Exchanging the order of the two episodes can preserve both
the final height and the total exported volume with complete delivery. -/
theorem permutation (z u v a b area : ℚ) :
    z + u - a + v - b = z + v - b + u - a ∧
    area*a + area*b = area*b + area*a := by constructor <;> ring

theorem age_discriminates :
    (10*(5/2)/3 : ℚ) = 25/3 ∧
    (10+10*(5/2-2)/3 : ℚ) = 35/3 ∧
    (25/3 + 1/100 : ℚ) < 35/3 - 1/100 := by norm_num

theorem missed_exchange :
    (2 + 1 + (3-3/2) + (2+3/2) : ℚ) = 3+2+2+1 ∧
    (0 : ℚ) < 3/2 := by norm_num

theorem pulse (background gain z delta k x : ℚ) :
    k*(background + gain*((z+delta)-x)) - k*(background + gain*(z-x)) =
      k*gain*delta := by ring

theorem pair_crps {a b : ℚ} (le : a ≤ b) :
    (|a-a|+|b-a|)/2 - (|a-b|+|b-a|)/8 = (b-a)/4 := by
  rw [sub_self, abs_zero, abs_of_nonneg (sub_nonneg.mpr le), abs_sub_comm a b,
      abs_of_nonneg (sub_nonneg.mpr le)]
  ring

end GeoLean.Numerics.MountainHistory

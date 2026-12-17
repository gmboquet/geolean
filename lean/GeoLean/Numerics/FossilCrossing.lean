import Mathlib.Tactic

namespace GeoLean.Numerics.FossilCrossing

/-- Ma decreases forward. The barrier is closed at equality. -/
theorem precedes (age distance speed closure : ℚ) (h : 0 < speed) :
    closure < age - distance / speed ↔ distance < (age - closure) * speed := by
  rw [← div_lt_iff₀ h]
  constructor <;> intro he <;> linarith

theorem closed_at_contact (age distance speed : ℚ) :
    ¬ age - distance / speed > age - distance / speed := lt_irrefl _

theorem later_contact (d v c : ℚ) (hv : 0 < v) (hd : 0 < d) :
    c - d / v < c := sub_lt_self c (div_pos hd hv)

def observed (occupancy detection falseAlarm : ℚ) :=
  occupancy * detection + (1 - occupancy) * falseAlarm

theorem uninformative (a b f : ℚ) : observed a f f = observed b f f := by
  unfold observed
  ring

theorem response (a b d f : ℚ) :
    observed a d f - observed b d f = (a - b) * (d - f) := by
  unfold observed
  ring

theorem six_histories (p : ℚ) :
    p * ((1:ℚ)/2) + (1-p) * (1/4) = (1+p)/4 := by ring

end GeoLean.Numerics.FossilCrossing

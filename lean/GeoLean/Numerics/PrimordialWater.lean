import Mathlib.Tactic

namespace GeoLean.Numerics.PrimordialWater

theorem local_balance (a s m g e l c d b : ℚ) :
    a+s+m+d =
      (a+g+e-l-c)+(s-e+c+d-b)+(m-g+b)+l := by ring

theorem half_condensation (s w : ℚ) : s+w/2-(w-w/2) = s := by ring

def step (x : ℚ × ℚ × ℚ) (f : ℚ) : ℚ × ℚ × ℚ :=
  let air := (x.2.1 + x.1*f)/4
  (x.1*(1-f),air,x.2.2+air)

theorem same_endpoints :
    (step (step (16,0,1/4) (1/2)) (1/2)).2 =
      (step (step (20,4,0) (1/4)) (1/4)).2 := by
  norm_num [step]

theorem early_pressure :
    (step (16,0,1/4) (1/2)).2.1 * (11/10) < 23/10 ∧
    23/10 < (step (20,4,0) (1/4)).2.1 * (11/10) := by
  norm_num [step]

theorem distinguish (a b r : ℚ) (h : 2*r < b-a) : a+r < b-r := by linarith

end GeoLean.Numerics.PrimordialWater

import Mathlib.Tactic

namespace GeoLean.Numerics.TransitExchange

/-- A single carrier is a water cohort, or a conservative label times
that cohort. Internal exchange cancels even with net recharge. -/
theorem transport (shallow deep evap taken down up f g : ℚ) :
    let a := shallow - evap - down + up
    let b := deep - taken - up + down
    a*(1-f)+b*(1-g)+(a*f+b*g)+evap+taken = shallow+deep := by
  dsimp
  ring

theorem net_export (x y d f g : ℚ) :
    (x-d)*f + (y+d)*g - (x*f+y*g) = d*(g-f) := by ring

theorem paired_exchange :
    (50 + 10 : ℚ) = 60 ∧
    (50*(1/2) + 50*(1/10) : ℚ)/60 = 1/2 ∧
    (10 : ℚ)/60 = 1/6 := by norm_num

theorem label_contrast (young old a b : ℚ) :
    ((1-a)*young+a*old)-((1-b)*young+b*old) = (a-b)*(old-young) := by ring

theorem indistinguishable (label a b : ℚ) :
    (1-a)*label+a*label = (1-b)*label+b*label := by ring

theorem filed_residual (x : ℚ) :
    180+20-60-(138+2*x) = 2-2*x ∧ (138+2*x)-34-(104+2*x) = 0 := by
  constructor <;> ring

theorem inconsistent_sensor {x : ℚ} (wet : 2-2*x = 0) (dry : 104+2*x = 102) : False := by
  linarith

end GeoLean.Numerics.TransitExchange

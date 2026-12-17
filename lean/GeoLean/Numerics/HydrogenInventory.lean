import Mathlib.Tactic

namespace GeoLean.Numerics.HydrogenInventory

theorem generation_and_trap (m r g f u e q : ℚ) :
    (r-g) + (m+f*g-u-e-q) + (1-f)*g + u + e + q = m+r := by ring

theorem implicit_rate (a d s j p dt q : ℚ)
    (h : q*(s*d+j*dt) = j*(a-d*s*p)) :
    q*(s*d) = j*(a-q*dt-p*s*d) := by linarith

theorem equal_early_stock :
    (4:ℚ)+1-1 = 5+0-1 ∧ (4:ℚ)+1 > 4 ∧ (5:ℚ)-1-1+2 = 5 := by norm_num

theorem excludes_finite
    (opening cap delivered meter bias remainder floor loss influx : ℚ)
    (hcap : opening ≤ cap) (hm : meter-bias ≤ delivered) (hr : floor ≤ remainder)
    (hl : 0 ≤ loss) (hb : opening+influx = delivered+remainder+loss)
    (h : cap < meter-bias+floor) : 0 < influx := by linarith

theorem same_pressure_rise (old inflow release : ℚ) :
    (old+inflow)+release = old+(inflow+release) := by ring

end GeoLean.Numerics.HydrogenInventory

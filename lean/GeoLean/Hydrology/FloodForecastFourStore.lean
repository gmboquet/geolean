import Mathlib.Tactic

/-! Pointwise conservation and a positive explicit step of the four-store model.
Time-continuous invariance and convergence are separate from this algebra. -/

namespace GeoLean.Hydrology.FloodForecastFourStore

def soilRate (soil capacity rain direct evap drain : ℝ) : ℝ :=
  (1 - direct) * rain * (1 - soil / capacity) - drain * soil - evap * soil / capacity

theorem soil_zero {capacity rain direct evap drain : ℝ} (rainNonnegative : 0 ≤ rain)
    (directAtMostOne : direct ≤ 1) :
    0 ≤ soilRate 0 capacity rain direct evap drain := by
  simpa [soilRate] using mul_nonneg (sub_nonneg.mpr directAtMostOne) rainNonnegative

theorem soil_capacity {capacity rain direct evap drain : ℝ} (positive : 0 < capacity)
    (evapNonnegative : 0 ≤ evap) (drainNonnegative : 0 ≤ drain) :
    soilRate capacity capacity rain direct evap drain ≤ 0 := by
  unfold soilRate
  rw [div_self positive.ne']
  have h : evap * capacity / capacity = evap := by field_simp
  rw [h]
  have hd := mul_nonneg drainNonnegative positive.le
  linarith

theorem capacity_safe_euler {soil capacity source loss dt : ℝ}
    (soilNonnegative : 0 ≤ soil) (soilBelow : soil ≤ capacity)
    (sourceNonnegative : 0 ≤ source) (dtNonnegative : 0 ≤ dt)
    (stable : dt * loss ≤ 1) (upperInward : source ≤ loss * capacity) :
    0 ≤ soil + dt * (source - loss * soil) ∧
      soil + dt * (source - loss * soil) ≤ capacity := by
  have hp : 0 ≤ 1 - dt * loss := sub_nonneg.mpr stable
  have h1 := mul_nonneg hp soilNonnegative
  have h2 := mul_nonneg dtNonnegative sourceNonnegative
  have h3 := mul_le_mul_of_nonneg_left soilBelow hp
  have h4 := mul_le_mul_of_nonneg_left upperInward dtNonnegative
  constructor <;> nlinarith only [h1, h2, h3, h4]

theorem positive_routed_euler {opening addition release dt : ℝ}
    (hState : 0 ≤ opening) (hIn : 0 ≤ addition) (hStep : 0 ≤ dt)
    (hStable : dt * release ≤ 1) :
    0 ≤ opening + dt * (addition - release * opening) := by
  have h1 := mul_nonneg (sub_nonneg.mpr hStable) hState
  have h2 := mul_nonneg hStep hIn
  nlinarith only [h1, h2]

theorem local_rates_conserve (rain direct saturation infiltration evaporation recharge
    fast base channel fraction : ℝ)
    (partition : direct + saturation + infiltration = rain) :
    (infiltration - evaporation - recharge) + (direct + saturation - fast) +
        (recharge - base) + (fast + base - channel) =
      rain - evaporation - fraction * channel - (1 - fraction) * channel := by
  rw [← partition]
  ring

theorem bank_step_conserves (opening intake captured kept returned : ℝ) :
    (opening + kept - returned) + (intake - captured + returned) + (captured - kept) =
      opening + intake := by ring

#print axioms capacity_safe_euler
#print axioms local_rates_conserve

end GeoLean.Hydrology.FloodForecastFourStore

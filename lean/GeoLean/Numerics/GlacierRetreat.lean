import Mathlib.Tactic

namespace GeoLean.Numerics.GlacierRetreat

/-- The active mask alone cannot close the basin inventory. Amounts
are water-equivalent masses after the surface step. -/
theorem remap_gap (pack ice exposed margin fraction toLand toMargin : ℚ) :
    (pack + ice + exposed + margin) -
      ((pack - fraction*pack) + (ice - fraction*ice) +
        (exposed + toLand) + (margin + toMargin)) =
      fraction*pack + fraction*ice - toLand - toMargin := by ring

theorem carrier_balance (opening pulse outflow lost : ℚ) :
    opening + pulse = (opening + pulse - outflow) + lost + (outflow - lost) := by ring

theorem incomplete_retreat :
    (1/4 : ℚ)*15 + (1/4)*180 = 195/4 ∧
    (1/4 : ℚ)*15 + (1/4)*180 - 15/4 = 45 := by norm_num

theorem peak_change :
    (100 + 95 + 5 : ℚ) = 50 + 585/4 + 15/4 ∧
    (95:ℚ) < 100 ∧ (50:ℚ) < 585/4 := by norm_num

theorem time_shift :
    (5*(1/2) + 15*(5/2) : ℚ)/20 - (10*(1/2) + 10*(5/2))/20 = 1/2 := by norm_num

/-- A band's density and depth errors co-occur. Retain their product. -/
theorem profile_bound (z rho dz dr : ℚ) :
    |(z + dz)*(rho + dr) - z*rho| ≤
      |dz| *(|rho| + |dr|) + |z| * |dr| := by
  rw [show (z + dz)*(rho + dr) - z*rho = dz*(rho+dr) + z*dr by ring]
  calc
    _ ≤ |dz*(rho+dr)| + |z*dr| := abs_add_le _ _
    _ = |dz| * |rho+dr| + |z| * |dr| := by rw [abs_mul, abs_mul]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (abs_add_le rho dr) (abs_nonneg dz)
      linarith

end GeoLean.Numerics.GlacierRetreat

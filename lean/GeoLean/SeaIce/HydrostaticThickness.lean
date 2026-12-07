import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Source-bound hydrostatic sea-ice thickness equations from Fons et al. (2023),
The Cryosphere 17, 2487–2508, printed p. 2488, Eqs. (1) and (2).
This formalizes the physical algebra. It does not certify the satellite retrieval,
the monthly gridding operation, or the neXtSIM simulation. -/

namespace GeoLean.SeaIce.HydrostaticThickness

noncomputable section

def fromIceFreeboard (waterDensity iceDensity snowDensity iceFreeboard snowDepth : ℝ) : ℝ :=
  (waterDensity * iceFreeboard + snowDensity * snowDepth) /
    (waterDensity - iceDensity)

def fromSnowFreeboard (waterDensity iceDensity snowDensity snowFreeboard snowDepth : ℝ) : ℝ :=
  (waterDensity * snowFreeboard + (snowDensity - waterDensity) * snowDepth) /
    (waterDensity - iceDensity)

theorem hydrostatic_balance_iff_ice_freeboard
    (waterDensity iceDensity snowDensity iceFreeboard snowDepth iceThickness : ℝ)
    (densityGap : waterDensity - iceDensity ≠ 0) :
    waterDensity * (iceThickness - iceFreeboard) =
      iceDensity * iceThickness + snowDensity * snowDepth ↔
    iceThickness = fromIceFreeboard waterDensity iceDensity snowDensity iceFreeboard snowDepth := by
  unfold fromIceFreeboard
  constructor
  · intro balance
    apply (eq_div_iff densityGap).2
    nlinarith [balance]
  · intro formula
    have balance := (eq_div_iff densityGap).1 formula
    nlinarith [balance]

theorem snow_and_ice_freeboard_equivalent
    (waterDensity iceDensity snowDensity iceFreeboard snowDepth : ℝ) :
    fromSnowFreeboard waterDensity iceDensity snowDensity (iceFreeboard + snowDepth) snowDepth =
      fromIceFreeboard waterDensity iceDensity snowDensity iceFreeboard snowDepth := by
  unfold fromSnowFreeboard fromIceFreeboard
  congr 1
  ring

theorem nonnegative_ice_freeboard_thickness
    (waterDensity iceDensity snowDensity iceFreeboard snowDepth : ℝ)
    (waterPositive : 0 ≤ waterDensity)
    (snowPositive : 0 ≤ snowDensity)
    (iceFreeboardNonnegative : 0 ≤ iceFreeboard)
    (snowDepthNonnegative : 0 ≤ snowDepth)
    (densityGap : iceDensity < waterDensity) :
    0 ≤ fromIceFreeboard waterDensity iceDensity snowDensity iceFreeboard snowDepth := by
  unfold fromIceFreeboard
  exact div_nonneg
    (add_nonneg (mul_nonneg waterPositive iceFreeboardNonnegative)
      (mul_nonneg snowPositive snowDepthNonnegative))
    (sub_nonneg.mpr densityGap.le)

end

end GeoLean.SeaIce.HydrostaticThickness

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

/-- Fons et al. (2023), printed p. 2488, Eq. (1), derived from zero vertical
force on the floating ice-and-snow column. The displayed force equality is the
integrated static momentum balance with gravitational acceleration factored
into each weight and buoyant force; it is not inferred from satellite data. -/
theorem floating_column_force_balance_iff_eq1
    (gravity waterDensity iceDensity snowDensity iceFreeboard snowDepth
      iceThickness : ℝ)
    (gravityNonzero : gravity ≠ 0)
    (densityGap : waterDensity - iceDensity ≠ 0) :
    gravity * waterDensity * (iceThickness - iceFreeboard) =
      gravity * (iceDensity * iceThickness + snowDensity * snowDepth) ↔
    iceThickness = fromIceFreeboard waterDensity iceDensity snowDensity
      iceFreeboard snowDepth := by
  have factor :
      (gravity * waterDensity * (iceThickness - iceFreeboard) =
       gravity * (iceDensity * iceThickness + snowDensity * snowDepth)) ↔
      waterDensity * (iceThickness - iceFreeboard) =
       iceDensity * iceThickness + snowDensity * snowDepth := by
    constructor
    · intro balance
      apply (mul_left_cancel₀ gravityNonzero)
      calc
        gravity * (waterDensity * (iceThickness - iceFreeboard)) =
          gravity * waterDensity * (iceThickness - iceFreeboard) := by ring
        _ = gravity * (iceDensity * iceThickness + snowDensity * snowDepth) := balance
    · intro balance
      calc
        gravity * waterDensity * (iceThickness - iceFreeboard) =
          gravity * (waterDensity * (iceThickness - iceFreeboard)) := by ring
        _ = gravity * (iceDensity * iceThickness + snowDensity * snowDepth) := by rw [balance]
  rw [factor]
  exact hydrostatic_balance_iff_ice_freeboard waterDensity iceDensity
    snowDensity iceFreeboard snowDepth iceThickness densityGap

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

#print axioms floating_column_force_balance_iff_eq1

end GeoLean.SeaIce.HydrostaticThickness

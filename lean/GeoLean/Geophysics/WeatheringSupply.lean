import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
Supply-bound verification for a steady-state silicate-weathering flux.

The released MErSiM v1.0 equation has the shape
`lithology * erosion * (1 - exp (-exposure))`. Its exposure must be
nonnegative in the intended physical regime. These theorems certify the
consequent nonnegativity and supply bound independently of any gridded data,
parameter fit, or empirical validation.
-/

namespace GeoLean.Geophysics

noncomputable def weatheringFlux (lithology erosion exposure : ℝ) : ℝ :=
  lithology * erosion * (1 - Real.exp (-exposure))

/- The Eq. 10 exposure after the steady-state regolith approximation. -/
noncomputable def weatheringExposureEq10 (reaction sigma thickness erosion : ℝ) : ℝ :=
  reaction / (sigma + 1) * Real.rpow (thickness / erosion) (sigma + 1)

noncomputable def weatheringFluxEq10
    (lithology reaction sigma thickness erosion : ℝ) : ℝ :=
  weatheringFlux lithology erosion
    (weatheringExposureEq10 reaction sigma thickness erosion)

theorem weatheringExposureEq10_nonnegative
    {reaction sigma thickness erosion : ℝ}
    (hr : 0 ≤ reaction) (hs : 0 < sigma + 1)
    (ht : 0 ≤ thickness) (he : 0 < erosion) :
    0 ≤ weatheringExposureEq10 reaction sigma thickness erosion := by
  unfold weatheringExposureEq10
  exact mul_nonneg (div_nonneg hr (le_of_lt hs))
    (Real.rpow_nonneg (div_nonneg ht (le_of_lt he)) (sigma + 1))

theorem weatheringFlux_nonnegative
    {lithology erosion exposure : ℝ}
    (hl : 0 ≤ lithology) (he : 0 ≤ erosion) (hx : 0 ≤ exposure) :
    0 ≤ weatheringFlux lithology erosion exposure := by
  have hexp : Real.exp (-exposure) ≤ 1 := by
    simpa only [Real.exp_zero] using
      (Real.exp_le_exp.mpr (neg_nonpos.mpr hx) : Real.exp (-exposure) ≤ Real.exp 0)
  exact mul_nonneg (mul_nonneg hl he) (sub_nonneg.mpr hexp)

theorem weatheringFlux_le_supply
    {lithology erosion exposure : ℝ}
    (hl : 0 ≤ lithology) (he : 0 ≤ erosion) :
    weatheringFlux lithology erosion exposure ≤ lithology * erosion := by
  unfold weatheringFlux
  have hfactor : 1 - Real.exp (-exposure) ≤ 1 := by
    linarith [Real.exp_pos (-exposure)]
  simpa only [mul_one] using
    (mul_le_mul_of_nonneg_left hfactor (mul_nonneg hl he))

theorem weatheringFlux_zero_exposure (lithology erosion : ℝ) :
    weatheringFlux lithology erosion 0 = 0 := by
  simp [weatheringFlux]

theorem weatheringFlux_zero_erosion (lithology exposure : ℝ) :
    weatheringFlux lithology 0 exposure = 0 := by
  simp [weatheringFlux]

theorem weatheringFluxEq10_nonnegative
    {lithology reaction sigma thickness erosion : ℝ}
    (hl : 0 ≤ lithology) (hr : 0 ≤ reaction)
    (hs : 0 < sigma + 1) (ht : 0 ≤ thickness) (he : 0 < erosion) :
    0 ≤ weatheringFluxEq10 lithology reaction sigma thickness erosion := by
  unfold weatheringFluxEq10
  exact weatheringFlux_nonnegative hl (le_of_lt he)
    (weatheringExposureEq10_nonnegative hr hs ht he)

theorem weatheringFluxEq10_le_supply
    {lithology reaction sigma thickness erosion : ℝ}
    (hl : 0 ≤ lithology) (he : 0 ≤ erosion) :
    weatheringFluxEq10 lithology reaction sigma thickness erosion ≤
      lithology * erosion := by
  unfold weatheringFluxEq10
  exact weatheringFlux_le_supply hl he

end GeoLean.Geophysics

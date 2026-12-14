import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A dissolved channel and a fixed-geometry permeability law make different
predictions for the same bulk volume. Pressure gradient G is positive in the
direction of flow. The fully developed solution assumes a circular channel,
constant viscosity, no slip and laminar flow. -/
namespace GeoLean.Hydrogeology.DissolutionChannel

noncomputable section
open Real

def speed (μ G R r : ℝ) : ℝ := G * (R^2 - r^2) / (4 * μ)

theorem wall (μ G R : ℝ) : speed μ G R R = 0 := by simp [speed]

/-- The axial momentum equation integrated from the regular axis to r.
Multiply the radial shear by the perimeter and recover the pressure force. -/
theorem momentum {μ : ℝ} (pos : 0 < μ) (G R r : ℝ) :
    HasDerivAt (speed μ G R) (-(G*r)/(2*μ)) r ∧
    2*π*r*μ*(-(G*r)/(2*μ)) + π*r^2*G = 0 := by
  constructor
  · unfold speed
    convert (((hasDerivAt_const r (R^2)).sub ((hasDerivAt_id' r).pow 2)).const_mul G).div_const
      (4*μ) using 1
    ring
  · field_simp
    ring

/-- Integrating the velocity over the circular section gives a fourth-power
dependence on channel radius. -/
theorem flow (μ G R : ℝ) :
    (∫ x in (0:ℝ)..R, 2*π*x*speed μ G R x) = π*G*R^4/(8*μ) := by
  let F : ℝ → ℝ := fun x => π*G*(2*R^2*x^2-x^4)/(8*μ)
  have h (x : ℝ) : HasDerivAt F (2*π*x*speed μ G R x) x := by
    unfold F speed
    convert (((((hasDerivAt_id' x).pow 2).const_mul (2*R^2)).sub
       ((hasDerivAt_id' x).pow 4)).const_mul (π*G)).div_const (8*μ) using 1
    ring
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := F) (a := 0) (b := R) (fun x _ => h x)
    (by unfold speed; exact Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [eq]
  unfold F
  ring

/-- Compare the integrated tube discharge with the Darcy discharge for
the whole plug. Here d and D denote diameters. -/
theorem darcy {μ G d D k : ℝ} (pos : 0 < μ) (drive : 0 < G) (width : 0 < D)
    (balance : k * π * (D/2)^2 * G / μ = π*G*(d/2)^4/(8*μ)) :
    k = d^4/(32*D^2) := by
  have hpi := Real.pi_pos
  field_simp at balance ⊢
  linarith

def factor (p : ℝ) := p^3/(1-p)^2

theorem factor_mono {x y : ℝ} (lo : 0 ≤ x) (h : x ≤ y) (hi : y < 1) :
    factor x ≤ factor y := by
  have hy := sub_pos.mpr hi
  exact div_le_div₀ (pow_nonneg (lo.trans h) 3) (pow_le_pow_left₀ lo h 3)
    (pow_pos hy 2) (pow_le_pow_left₀ hy.le (sub_le_sub_left h 1) 2)

/-- Bound any change in the porosity-only closure under fixed geometry. -/
theorem capped_gain {old new : ℝ} (start : 0.1407 ≤ old) (ho : old < 1)
    (hn : 0 ≤ new) (cap : new ≤ 0.60) :
    factor new < 358 * factor old := by
  have a := factor_mono (by norm_num : (0:ℝ) ≤ 0.1407) start ho
  have b := factor_mono hn cap (by norm_num)
  have c : factor 0.60 < 358 * factor 0.1407 := by norm_num [factor]
  linarith

/-- A localized gain has a limited volumetric extent if the remainder of the
sample cannot lose porosity. -/
theorem treated_fraction {fraction old localPhi rest finalPhi : ℝ}
    (range : 0 ≤ fraction ∧ fraction ≤ 1)
    (gain : old < localPhi) (outside : old ≤ rest)
    (average : finalPhi = fraction * localPhi + (1-fraction)*rest) :
    fraction ≤ (finalPhi-old)/(localPhi-old) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr range.2) (sub_nonneg.mpr outside)]

end
end GeoLean.Hydrogeology.DissolutionChannel

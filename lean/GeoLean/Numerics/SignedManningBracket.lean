import GeoLean.Numerics.MonotoneBracket
import Mathlib.Tactic

/-!
# Exact signed-power comparisons for a Manning outlet

The law is conditional on steady uniform flow and an adopted geometry. The
signed transformation avoids roots and preserves the sign of a mismatch
even when the shifted characteristic flux becomes negative.
-/
namespace GeoLean.Numerics.SignedManningBracket

open Set

def signedSixth (value : ℝ) : ℝ := value * |value| ^ 5

theorem signedSixth_of_nonnegative {value : ℝ} (nonnegative : 0 ≤ value) :
    signedSixth value = value ^ 6 := by
  simp only [signedSixth, abs_of_nonneg nonnegative]
  ring

theorem signedSixth_of_negative {value : ℝ} (negative : value < 0) :
    signedSixth value = -((-value) ^ 6) := by
  simp only [signedSixth, abs_of_neg negative]
  ring

theorem signedSixth_strictMono : StrictMono signedSixth := by
  intro x y ordered
  by_cases yn : 0 ≤ y
  · by_cases xn : 0 ≤ x
    · rw [signedSixth_of_nonnegative xn, signedSixth_of_nonnegative yn]
      exact (pow_lt_pow_iff_left₀ xn yn (by decide : (6 : ℕ) ≠ 0)).2 ordered
    · rw [signedSixth_of_negative (lt_of_not_ge xn), signedSixth_of_nonnegative yn]
      have positive : 0 < -x := neg_pos.mpr (lt_of_not_ge xn)
      exact (neg_lt_zero.mpr (pow_pos positive 6)).trans_le (pow_nonneg yn _)
  · have yneg := lt_of_not_ge yn
    have xneg := ordered.trans yneg
    rw [signedSixth_of_negative xneg, signedSixth_of_negative yneg]
    have powers := (pow_lt_pow_iff_left₀ (neg_pos.mpr yneg).le (neg_pos.mpr xneg).le
      (by decide : (6 : ℕ) ≠ 0)).2 (neg_lt_neg ordered)
    exact neg_lt_neg powers

theorem signedSixth_continuous : Continuous signedSixth := by
  unfold signedSixth
  fun_prop

/-- The unsigned Manning term uses a nonnegative two-thirds power of
hydraulic radius and the positive square root of energy slope. -/
theorem manning_power_identity
    (area radius slope radiusTwoThirds sqrtSlope : ℝ)
    (radiusLaw : radiusTwoThirds ^ 3 = radius ^ 2)
    (slopeLaw : sqrtSlope ^ 2 = slope) :
    (area * radiusTwoThirds * sqrtSlope) ^ 6 = slope ^ 3 * area ^ 6 * radius ^ 4 := by
  calc
    _ = area ^ 6 * (radiusTwoThirds ^ 3) ^ 2 * (sqrtSlope ^ 2) ^ 3 := by ring
    _ = _ := by rw [radiusLaw, slopeLaw]; ring

/-- This equivalence also rejects a negative shifted flux. Squaring an
unsigned discharge mismatch could otherwise admit a reverse-flow root. -/
theorem signed_manning_zero_iff
    (flow offset roughness area radius slope radiusTwoThirds sqrtSlope : ℝ)
    (roughnessPositive : 0 < roughness)
    (ratingNonnegative : 0 ≤ area * radiusTwoThirds * sqrtSlope)
    (radiusLaw : radiusTwoThirds ^ 3 = radius ^ 2)
    (slopeLaw : sqrtSlope ^ 2 = slope) :
    signedSixth ((flow - offset) * roughness) - slope ^ 3 * area ^ 6 * radius ^ 4 = 0 ↔
      flow = area * radiusTwoThirds * sqrtSlope / roughness + offset := by
  have rightSide : slope ^ 3 * area ^ 6 * radius ^ 4 =
      signedSixth (area * radiusTwoThirds * sqrtSlope) := by
    rw [signedSixth_of_nonnegative ratingNonnegative]
    exact (manning_power_identity area radius slope radiusTwoThirds sqrtSlope radiusLaw slopeLaw).symm
  rw [rightSide, sub_eq_zero]
  constructor
  · intro transformed
    have matching := signedSixth_strictMono.injective transformed
    have shifted := (eq_div_iff roughnessPositive.ne').2 matching
    linarith
  · intro original
    apply congrArg signedSixth
    rw [original, add_sub_cancel_right]
    exact div_mul_cancel₀ _ roughnessPositive.ne'

/-- At fixed positive section width, a deeper strictly wet rectangular
section has a larger hydraulic radius. -/
theorem rectangular_radius_increases {width h₁ h₂ : ℝ}
    (widthPositive : 0 < width) (wet : 0 < h₁) (ordered : h₁ < h₂) :
    width * h₁ / (width + 2 * h₁) < width * h₂ / (width + 2 * h₂) := by
  have firstDenominator : 0 < width + 2 * h₁ := by linarith
  have secondDenominator : 0 < width + 2 * h₂ := by linarith
  apply (div_lt_div_iff₀ firstDenominator secondDenominator).2
  have difference : 0 < width * width * (h₂ - h₁) :=
    mul_pos (mul_pos widthPositive widthPositive) (sub_pos.mpr ordered)
  nlinarith only [difference]

/-- For a decreasing characteristic and a nondecreasing right-side
power term, the signed residual retains the strict order used by the
interval bisection theorem. -/
theorem signed_residual_strictAntiOn
    (domain : Set ℝ) (capacity ratingPower : ℝ → ℝ) (roughness offset : ℝ)
    (roughnessPositive : 0 < roughness)
    (characteristic : StrictAntiOn capacity domain)
    (geometry : MonotoneOn ratingPower domain) :
    StrictAntiOn
      (fun c => signedSixth ((capacity c - offset) * roughness) - ratingPower c) domain := by
  intro x xIn y yIn order
  have flow := mul_lt_mul_of_pos_right
    (sub_lt_sub_right (characteristic xIn yIn order) offset) roughnessPositive
  have shifted := signedSixth_strictMono flow
  dsimp
  linarith [geometry xIn yIn order.le]

theorem signed_residual_unique_root
    {left right : ℝ} (capacity ratingPower : ℝ → ℝ) (roughness offset : ℝ)
    (ordered : left ≤ right) (roughnessPositive : 0 < roughness)
    (characteristic : StrictAntiOn capacity (Icc left right))
    (geometry : MonotoneOn ratingPower (Icc left right))
    (capacityContinuous : ContinuousOn capacity (Icc left right))
    (geometryContinuous : ContinuousOn ratingPower (Icc left right))
    (leftSign : 0 ≤ signedSixth ((capacity left - offset) * roughness) - ratingPower left)
    (rightSign : signedSixth ((capacity right - offset) * roughness) - ratingPower right ≤ 0) :
    ∃! c, c ∈ Icc left right ∧
      signedSixth ((capacity c - offset) * roughness) - ratingPower c = 0 := by
  have shifted : ContinuousOn (fun c => (capacity c - offset) * roughness) (Icc left right) :=
    (capacityContinuous.sub continuousOn_const).mul continuousOn_const
  have residual :=
    (signedSixth_continuous.comp_continuousOn shifted).sub geometryContinuous
  exact GeoLean.Numerics.MonotoneBracket.existsUnique_zero_of_decreasing_bracket
    ordered residual (signed_residual_strictAntiOn (Icc left right) capacity ratingPower
      roughness offset roughnessPositive characteristic geometry) leftSign rightSign

/-- Pointwise ordering of decreasing physical residuals orders their
roots. This applies to the endpoint combinations of adopted parameter bands. -/
theorem bracket_corner_root_order
    (domain : Set ℝ) (lowerResidual upperResidual : ℝ → ℝ) (x y : ℝ)
    (xIn : x ∈ domain) (yIn : y ∈ domain)
    (upperDecreases : StrictAntiOn upperResidual domain)
    (cornerOrder : ∀ c ∈ domain, lowerResidual c ≤ upperResidual c)
    (lowerZero : lowerResidual x = 0) (upperZero : upperResidual y = 0) :
    x ≤ y := by
  by_contra! contrary
  have contradiction := upperDecreases yIn xIn contrary
  linarith [cornerOrder x xIn]

end GeoLean.Numerics.SignedManningBracket

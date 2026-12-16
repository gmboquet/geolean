import Mathlib.Tactic

/-! Exact value and secant bounds for monotone laws specified at uncertain knots. -/

namespace GeoLean.Numerics.MonotoneAffineFamily

/-- Any earlier lower bound and later upper bound also constrain this ordinate. -/
theorem order_refines_ordinate {ι : Type*} [Preorder ι] (f : ι → ℝ) (monotone : Monotone f)
    {earlier index later : ι} {lower upper : ℝ}
    (before : earlier ≤ index) (after : index ≤ later)
    (floor : lower ≤ f earlier) (ceiling : f later ≤ upper) :
    lower ≤ f index ∧ f index ≤ upper :=
  ⟨floor.trans (monotone before), (monotone after).trans ceiling⟩

/-- The ordered lower and upper profiles each give a feasible member. -/
theorem ordered_extrema_are_feasible {ι : Type*} [Preorder ι]
    (rawLower rawUpper lower upper : ι → ℝ)
    (lowerMonotone : Monotone lower) (upperMonotone : Monotone upper)
    (originalLower : ∀ i, rawLower i ≤ lower i)
    (originalUpper : ∀ i, upper i ≤ rawUpper i)
    (nonempty : ∀ i, lower i ≤ upper i) :
    (Monotone lower ∧ ∀ i, rawLower i ≤ lower i ∧ lower i ≤ rawUpper i) ∧
      (Monotone upper ∧ ∀ i, rawLower i ≤ upper i ∧ upper i ≤ rawUpper i) :=
  ⟨⟨lowerMonotone, fun i => ⟨originalLower i, (nonempty i).trans (originalUpper i)⟩⟩,
    ⟨upperMonotone, fun i => ⟨(originalLower i).trans (nonempty i), originalUpper i⟩⟩⟩

/-- Convex interpolation transports ordered knot bounds to the identical position. -/
theorem affine_value_bounds {t lo₀ lo₁ v₀ v₁ hi₀ hi₁ : ℝ}
    (nonnegative : 0 ≤ t) (atMostOne : t ≤ 1)
    (leftLower : lo₀ ≤ v₀) (rightLower : lo₁ ≤ v₁)
    (leftUpper : v₀ ≤ hi₀) (rightUpper : v₁ ≤ hi₁) :
    (1 - t) * lo₀ + t * lo₁ ≤ (1 - t) * v₀ + t * v₁ ∧
      (1 - t) * v₀ + t * v₁ ≤ (1 - t) * hi₀ + t * hi₁ := by
  have complement := sub_nonneg.mpr atMostOne
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left leftLower complement)
      (mul_le_mul_of_nonneg_left rightLower nonnegative),
    add_le_add (mul_le_mul_of_nonneg_left leftUpper complement)
      (mul_le_mul_of_nonneg_left rightUpper nonnegative)⟩

/-- A bound between distinct abscissae is valid for every pair in the ordered knot bands. -/
theorem affine_secant_bounds {length lo₀ v₀ v₁ hi₁ : ℝ}
    (positive : 0 < length) (ordered : v₀ ≤ v₁)
    (leftLower : lo₀ ≤ v₀) (rightUpper : v₁ ≤ hi₁) :
    0 ≤ (v₁ - v₀) / length ∧ (v₁ - v₀) / length ≤ (hi₁ - lo₀) / length := by
  exact ⟨div_nonneg (sub_nonneg.mpr ordered) positive.le,
    div_le_div_of_nonneg_right (sub_le_sub rightUpper leftLower) positive.le⟩

/-- Uniform secant bounds compose along adjacent segments of a continuous interpolant. -/
theorem secant_chain {a b c fa fb fc slope : ℝ}
    (leftLower : 0 ≤ fb - fa) (rightLower : 0 ≤ fc - fb)
    (leftUpper : fb - fa ≤ slope * (b - a)) (rightUpper : fc - fb ≤ slope * (c - b)) :
    0 ≤ fc - fa ∧ fc - fa ≤ slope * (c - a) := by
  constructor
  · linarith only [leftLower, rightLower]
  · linarith only [leftUpper, rightUpper]

end GeoLean.Numerics.MonotoneAffineFamily

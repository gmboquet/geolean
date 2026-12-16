import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Signed subwindow integrals with a complete-support budget

The bound uses the rates on the selected subwindow and on its complement.
Neither contribution is required to be nonnegative.
-/

namespace GeoLean.Numerics.ClippedIntegralBudget

open MeasureTheory

theorem signed_subwindow_bounds
    {duration elapsed lower upper wholeLow wholeHigh selected excluded : ℝ}
    (selectedRate : elapsed * lower ≤ selected ∧ selected ≤ elapsed * upper)
    (excludedRate : (duration - elapsed) * lower ≤ excluded ∧
      excluded ≤ (duration - elapsed) * upper)
    (whole : wholeLow ≤ selected + excluded ∧ selected + excluded ≤ wholeHigh) :
    max (elapsed * lower) (wholeLow - (duration - elapsed) * upper) ≤ selected ∧
      selected ≤ min (elapsed * upper) (wholeHigh - (duration - elapsed) * lower) := by
  constructor
  · exact max_le selectedRate.1 (by linarith only [whole.1, excludedRate.2])
  · exact le_min selectedRate.2 (by linarith only [whole.2, excludedRate.1])

theorem bounded_integral
    (rate : ℝ → ℝ) {start stop lower upper : ℝ}
    (ordered : start ≤ stop) (integrable : IntervalIntegrable rate volume start stop)
    (values : ∀ u ∈ Set.Icc start stop, lower ≤ rate u ∧ rate u ≤ upper) :
    (stop - start) * lower ≤ (∫ u in start..stop, rate u) ∧
      (∫ u in start..stop, rate u) ≤ (stop - start) * upper := by
  have below := intervalIntegral.integral_mono_on ordered intervalIntegrable_const integrable
    (fun u hu => (values u hu).1)
  have above := intervalIntegral.integral_mono_on ordered integrable intervalIntegrable_const
    (fun u hu => (values u hu).2)
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using And.intro below above

theorem clipped_integral_bounds
    (rate : ℝ → ℝ) {a b start stop lower upper wholeLow wholeHigh : ℝ}
    (before : a ≤ start) (during : start ≤ stop) (after : stop ≤ b)
    (pre : IntervalIntegrable rate volume a start)
    (kept : IntervalIntegrable rate volume start stop)
    (post : IntervalIntegrable rate volume stop b)
    (values : ∀ u ∈ Set.Icc a b, lower ≤ rate u ∧ rate u ≤ upper)
    (whole : wholeLow ≤ (∫ u in a..b, rate u) ∧ (∫ u in a..b, rate u) ≤ wholeHigh) :
    max ((stop - start) * lower) (wholeLow - ((b - a) - (stop - start)) * upper) ≤
        (∫ u in start..stop, rate u) ∧
      (∫ u in start..stop, rate u) ≤
        min ((stop - start) * upper) (wholeHigh - ((b - a) - (stop - start)) * lower) := by
  have prefixBounds := bounded_integral rate before pre
    (fun u hu => values u ⟨hu.1, hu.2.trans (during.trans after)⟩)
  have middleBounds := bounded_integral rate during kept
    (fun u hu => values u ⟨before.trans hu.1, hu.2.trans after⟩)
  have suffixBounds := bounded_integral rate after post
    (fun u hu => values u ⟨before.trans (during.trans hu.1), hu.2⟩)
  have excluded :
      ((b - a) - (stop - start)) * lower ≤
          (∫ u in a..start, rate u) + ∫ u in stop..b, rate u ∧
        (∫ u in a..start, rate u) + ∫ u in stop..b, rate u ≤
          ((b - a) - (stop - start)) * upper := by
    constructor
    · nlinarith only [prefixBounds.1, suffixBounds.1]
    · nlinarith only [prefixBounds.2, suffixBounds.2]
  have joined :
      (∫ u in start..stop, rate u) + ((∫ u in a..start, rate u) + ∫ u in stop..b, rate u) =
        ∫ u in a..b, rate u := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (pre.trans kept) post,
      ← intervalIntegral.integral_add_adjacent_intervals pre kept]
    ring
  exact signed_subwindow_bounds middleBounds excluded ⟨whole.1.trans_eq joined.symm, joined.trans_le whole.2⟩

theorem affine_interpolant_bounds {x y t : ℝ} (low : 0 ≤ t) (high : t ≤ 1) :
    min x y ≤ (1 - t) * x + t * y ∧ (1 - t) * x + t * y ≤ max x y := by
  have remain : 0 ≤ 1 - t := sub_nonneg.mpr high
  constructor
  · calc
      min x y = (1 - t) * min x y + t * min x y := by ring
      _ ≤ (1 - t) * x + t * y := add_le_add
        (mul_le_mul_of_nonneg_left (min_le_left _ _) remain)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) low)
  · calc
      (1 - t) * x + t * y ≤ (1 - t) * max x y + t * max x y := add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left _ _) remain)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) low)
      _ = max x y := by ring

end GeoLean.Numerics.ClippedIntegralBudget

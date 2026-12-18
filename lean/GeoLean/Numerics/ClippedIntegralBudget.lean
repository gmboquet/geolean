import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Signed subwindow integrals with a complete-support budget

Signed subwindow bounds use rates on the selected support and its complement.
The nonnegative case also admits a whole-window upper bound when no finite rate
ceiling is provided. Adjacent interval integrals can be booked as shared sums
of externally supplied amounts.
-/

namespace GeoLean.Numerics.ClippedIntegralBudget

open MeasureTheory
open scoped BigOperators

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

private theorem split_clipped_integral
    (rate : ℝ → ℝ) {a b start stop : ℝ}
    (pre : IntervalIntegrable rate volume a start)
    (kept : IntervalIntegrable rate volume start stop)
    (post : IntervalIntegrable rate volume stop b) :
    (∫ u in start..stop, rate u) + ((∫ u in a..start, rate u) + ∫ u in stop..b, rate u) =
      ∫ u in a..b, rate u := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (pre.trans kept) post,
    ← intervalIntegral.integral_add_adjacent_intervals pre kept]
  ring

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
  have joined := split_clipped_integral rate pre kept post
  exact signed_subwindow_bounds middleBounds excluded ⟨whole.1.trans_eq joined.symm, joined.trans_le whole.2⟩

/-- A nonnegative rate on a cropped support inherits the whole-window ceiling. -/
theorem nonnegative_clipped_integral_bounds
    (rate : ℝ → ℝ) {a b start stop wholeHigh : ℝ}
    (before : a ≤ start) (during : start ≤ stop) (after : stop ≤ b)
    (pre : IntervalIntegrable rate volume a start)
    (kept : IntervalIntegrable rate volume start stop)
    (post : IntervalIntegrable rate volume stop b)
    (nonnegative : ∀ u ∈ Set.Icc a b, 0 ≤ rate u)
    (whole : (∫ u in a..b, rate u) ≤ wholeHigh) :
    0 ≤ (∫ u in start..stop, rate u) ∧ (∫ u in start..stop, rate u) ≤ wholeHigh := by
  have prefixNonneg := intervalIntegral.integral_nonneg (μ := volume) before
    (fun u hu => nonnegative u ⟨hu.1, hu.2.trans (during.trans after)⟩)
  have suffixNonneg := intervalIntegral.integral_nonneg (μ := volume) after
    (fun u hu => nonnegative u ⟨before.trans (during.trans hu.1), hu.2⟩)
  refine ⟨intervalIntegral.integral_nonneg during
    (fun u hu => nonnegative u ⟨before.trans hu.1, hu.2.trans after⟩), ?_⟩
  calc
    (∫ u in start..stop, rate u) ≤
        (∫ u in start..stop, rate u) + ((∫ u in a..start, rate u) + ∫ u in stop..b, rate u) :=
      le_add_of_nonneg_right (add_nonneg prefixNonneg suffixNonneg)
    _ = ∫ u in a..b, rate u := split_clipped_integral rate pre kept post
    _ ≤ wholeHigh := whole

/-- Adjacent, integrable intervals sum to the exact enclosing interval integral. -/
theorem sum_adjacent_integrals
    (rate : ℝ → ℝ) (knot : ℕ → ℝ) (n : ℕ)
    (pieces : ∀ i < n, IntervalIntegrable rate volume (knot i) (knot (i + 1))) :
    IntervalIntegrable rate volume (knot 0) (knot n) ∧
      (∑ i ∈ Finset.range n, ∫ u in knot i..knot (i + 1), rate u) = ∫ u in knot 0..knot n, rate u := by
  induction n with
  | zero => simp
  | succ n ih =>
      have leading := ih (fun i hi => pieces i (hi.trans (Nat.lt_succ_self n)))
      have last := pieces n (Nat.lt_succ_self n)
      refine ⟨leading.1.trans last, ?_⟩
      rw [Finset.sum_range_succ, leading.2, intervalIntegral.integral_add_adjacent_intervals leading.1 last]

/-- The combined amounts entering the named ports recover the interval total
when each complete slab books the same supply rate across those ports. -/
theorem sum_external_amount_on_adjacent_intervals
    {Port : Type*} (ports : Finset Port) (amount : ℕ → Port → ℝ)
    (rate : ℝ → ℝ) (knot : ℕ → ℝ) (n : ℕ)
    (pieces : ∀ i < n, IntervalIntegrable rate volume (knot i) (knot (i + 1)))
    (booked : ∀ i < n, (∑ p ∈ ports, amount i p) = ∫ u in knot i..knot (i + 1), rate u) :
    (∑ i ∈ Finset.range n, ∑ p ∈ ports, amount i p) = ∫ u in knot 0..knot n, rate u := by
  calc
    (∑ i ∈ Finset.range n, ∑ p ∈ ports, amount i p) =
        ∑ i ∈ Finset.range n, ∫ u in knot i..knot (i + 1), rate u :=
      Finset.sum_congr rfl (fun i hi => booked i (Finset.mem_range.mp hi))
    _ = ∫ u in knot 0..knot n, rate u := (sum_adjacent_integrals rate knot n pieces).2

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

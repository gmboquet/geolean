import GeoLean.Numerics.ConservativeInputSupport
import Mathlib.Tactic

/-! A point outlet conversion and its time-support enclosure.

The balances supply the signed rate of the terminal stock. Each traversed
time piece must cover the same admissible trajectory. Clock offsets and
output conversion terms come from separate admission premises. This result
does not turn an interval-mean flow into a point gauge observation. -/

namespace GeoLean.Numerics.PointOutletEnvelope

open MeasureTheory
open scoped BigOperators

/-- Both incoming stocks consume the same bound on retained mass. The
remaining inventory can sharpen the channel growth term when the lower
terminal stock is known throughout the support. -/
theorem terminal_rate_band
    {fastStock baseStock terminalStock fastRate baseRate terminalRate : ℝ}
    {fastRateUpper baseRateUpper terminalRateLower terminalRateUpper : ℝ}
    {stockLower stockUpper inventoryUpper : ℝ}
    (fastNonnegative : 0 ≤ fastStock) (baseNonnegative : 0 ≤ baseStock)
    (fastRateNonnegative : 0 ≤ fastRate) (baseRateNonnegative : 0 ≤ baseRate)
    (terminalRateNonnegative : 0 ≤ terminalRateLower) (stockNonnegative : 0 ≤ stockLower)
    (terminalBand : stockLower ≤ terminalStock ∧ terminalStock ≤ stockUpper)
    (terminalRates : terminalRateLower ≤ terminalRate ∧ terminalRate ≤ terminalRateUpper)
    (fastRateBound : fastRate ≤ fastRateUpper) (baseRateBound : baseRate ≤ baseRateUpper)
    (sharedInventory : fastStock + baseStock + terminalStock ≤ inventoryUpper) :
    -(terminalRateUpper * stockUpper) ≤
      fastRate * fastStock + baseRate * baseStock - terminalRate * terminalStock ∧
    fastRate * fastStock + baseRate * baseStock - terminalRate * terminalStock ≤
      max fastRateUpper baseRateUpper * (inventoryUpper - stockLower) -
        terminalRateLower * stockLower := by
  have hStock := stockNonnegative.trans terminalBand.1
  have hRate := terminalRateNonnegative.trans terminalRates.1
  have hFast := mul_nonneg fastRateNonnegative fastNonnegative
  have hBase := mul_nonneg baseRateNonnegative baseNonnegative
  have outUpper := mul_le_mul terminalRates.2 terminalBand.2 hStock (hRate.trans terminalRates.2)
  have outLower := mul_le_mul terminalRates.1 terminalBand.1 stockNonnegative hRate
  have inflow := fastRateBound.trans (le_max_left fastRateUpper baseRateUpper)
  have inflow' := baseRateBound.trans (le_max_right fastRateUpper baseRateUpper)
  have inflowUpper := (add_le_add (mul_le_mul_of_nonneg_right inflow fastNonnegative)
    (mul_le_mul_of_nonneg_right inflow' baseNonnegative)).trans_eq
      (by ring : max fastRateUpper baseRateUpper * fastStock +
        max fastRateUpper baseRateUpper * baseStock =
        max fastRateUpper baseRateUpper * (fastStock + baseStock))
  have remaining := mul_le_mul_of_nonneg_left
    (show fastStock + baseStock ≤ inventoryUpper - stockLower by
      linarith only [sharedInventory, terminalBand.1])
    (fastRateNonnegative.trans inflow)
  exact ⟨by linarith only [hFast, hBase, outUpper],
    sub_le_sub (inflowUpper.trans remaining) outLower⟩

/-- Use the admitted integral balance on this exact time piece. No
differentiability at the endpoints of adjacent pieces is required. -/
theorem forward_increment_of_integrated_rate (stock rate : ℝ → ℝ)
    (start finish rateLower rateUpper : ℝ) (ordered : start ≤ finish)
    (integrable : IntervalIntegrable rate volume start finish)
    (rateBand : ∀ t ∈ Set.Icc start finish, rateLower ≤ rate t ∧ rate t ≤ rateUpper)
    (balance : stock finish - stock start = ∫ t in start..finish, rate t) :
    rateLower * (finish - start) ≤ stock finish - stock start ∧
      stock finish - stock start ≤ rateUpper * (finish - start) := by
  have lower := intervalIntegral.integral_mono_on ordered intervalIntegrable_const integrable
      (fun t ht => (rateBand t ht).1)
  have upper := intervalIntegral.integral_mono_on ordered integrable intervalIntegrable_const
      (fun t ht => (rateBand t ht).2)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at lower upper
  rw [balance, mul_comm rateLower (finish - start), mul_comm rateUpper (finish - start)]
  exact ⟨lower, upper⟩

/-- Propagate an endpoint band forward through a signed increment. -/
theorem transport_forward {startValue endValue valueLower valueUpper dn up : ℝ}
    (known : valueLower ≤ startValue ∧ startValue ≤ valueUpper)
    (increment : dn ≤ endValue - startValue ∧ endValue - startValue ≤ up) :
    valueLower + dn ≤ endValue ∧ endValue ≤ valueUpper + up := by
  constructor <;> linarith only [known.1, known.2, increment.1, increment.2]

/-- Reverse the signed increment when the known enclosure is at the
right endpoint. A rising bound then lowers the left bound. -/
theorem transport_backward {startValue endValue valueLower valueUpper dn up : ℝ}
    (known : valueLower ≤ endValue ∧ endValue ≤ valueUpper)
    (increment : dn ≤ endValue - startValue ∧ endValue - startValue ≤ up) :
    valueLower - up ≤ startValue ∧ startValue ≤ valueUpper - dn := by
  constructor <;> linarith only [known.1, known.2, increment.1, increment.2]

/-- Only contiguous values from the same trajectory telescope. -/
theorem consecutive_increment_band (trajectory lower upper : ℕ → ℝ) (n : ℕ)
    (eachPiece : ∀ i < n, lower i ≤ trajectory (i + 1) - trajectory i ∧
      trajectory (i + 1) - trajectory i ≤ upper i) :
    (∑ i ∈ Finset.range n, lower i) ≤ trajectory n - trajectory 0 ∧
      trajectory n - trajectory 0 ≤ ∑ i ∈ Finset.range n, upper i := by
  rw [← Finset.sum_range_sub trajectory n]
  exact ⟨Finset.sum_le_sum (fun i hi => (eachPiece i (Finset.mem_range.mp hi)).1),
    Finset.sum_le_sum (fun i hi => (eachPiece i (Finset.mem_range.mp hi)).2)⟩

private theorem linear_in_clock_range {coefficient lower upper displacement : ℝ}
    (clock : lower ≤ displacement ∧ displacement ≤ upper) :
    min (coefficient * lower) (coefficient * upper) ≤ coefficient * displacement ∧
      coefficient * displacement ≤ max (coefficient * lower) (coefficient * upper) := by
  by_cases nonnegative : 0 ≤ coefficient
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left clock.1 nonnegative),
      (mul_le_mul_of_nonneg_left clock.2 nonnegative).trans (le_max_right _ _)⟩
  · have nonpositive := le_of_not_ge nonnegative
    exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left clock.2 nonpositive),
      (mul_le_mul_of_nonpos_left clock.1 nonpositive).trans (le_max_left _ _)⟩

/-- The four endpoint products of the signed rate and clock rectangles
cover every admissible displacement of either sign. The forward and backward
premises concern the actual displacement and its full traversed support. -/
theorem signed_clock_increment_band
    {change displacement rateLower rateUpper clockLower clockUpper : ℝ}
    (clock : clockLower ≤ displacement ∧ displacement ≤ clockUpper)
    (forward : 0 ≤ displacement →
      rateLower * displacement ≤ change ∧ change ≤ rateUpper * displacement)
    (backward : displacement ≤ 0 →
      rateUpper * displacement ≤ change ∧ change ≤ rateLower * displacement) :
    min (min (rateLower * clockLower) (rateLower * clockUpper))
        (min (rateUpper * clockLower) (rateUpper * clockUpper)) ≤ change ∧
    change ≤ max (max (rateLower * clockLower) (rateLower * clockUpper))
        (max (rateUpper * clockLower) (rateUpper * clockUpper)) := by
  have low := linear_in_clock_range (coefficient := rateLower) clock
  have high := linear_in_clock_range (coefficient := rateUpper) clock
  by_cases later : 0 ≤ displacement
  · exact ⟨(min_le_left _ _).trans (low.1.trans (forward later).1),
      (forward later).2.trans (high.2.trans (le_max_right _ _))⟩
  · have earlier := backward (le_of_not_ge later)
    exact ⟨(min_le_right _ _).trans (high.1.trans earlier.1),
      earlier.2.trans (low.2.trans (le_max_left _ _))⟩

/-- Enclose the complete translated sample location, rather than restricting
a clock uncertainty interval after observing forecast support. -/
theorem translated_clock_covered
    {supportStart supportEnd label offsetLower offsetUpper offset : ℝ}
    (clock : offsetLower ≤ offset ∧ offset ≤ offsetUpper)
    (left : supportStart ≤ label + offsetLower)
    (right : label + offsetUpper ≤ supportEnd) :
    label + offset ∈ Set.Icc supportStart supportEnd :=
  ⟨left.trans (add_le_add_left clock.1 label), (add_le_add_left clock.2 label).trans right⟩

/-- A common clock translation preserves strict ordering even when the
individual clock intervals happen to overlap. -/
theorem common_clock_preserves_order {first second offset : ℝ} (ordered : first < second) :
    first + offset < second + offset := add_lt_add_right ordered _

/-- Enclose point discharge from the terminal stock and positive conversion
factors. The admitted signed error is on the same gauge support. All premises
can refer to one jointly feasible physical assignment. -/
theorem point_outlet_with_signed_error
    {area delivery release stock recorded offset : ℝ}
    {areaLower areaUpper deliveryLower deliveryUpper releaseLower releaseUpper : ℝ}
    {stockLower stockUpper offsetLower offsetUpper : ℝ}
    (areaNonnegative : 0 ≤ areaLower) (deliveryNonnegative : 0 ≤ deliveryLower)
    (releaseNonnegative : 0 ≤ releaseLower) (stockNonnegative : 0 ≤ stock)
    (areaBand : areaLower ≤ area ∧ area ≤ areaUpper)
    (deliveryBand : deliveryLower ≤ delivery ∧ delivery ≤ deliveryUpper)
    (releaseBand : releaseLower ≤ release ∧ release ≤ releaseUpper)
    (stockBand : stockLower ≤ stock ∧ stock ≤ stockUpper)
    (errorBand : offsetLower ≤ offset ∧ offset ≤ offsetUpper)
    (pointLaw : recorded = area * delivery * release * stock + offset) :
    areaLower * deliveryLower * releaseLower * max 0 stockLower + offsetLower ≤ recorded ∧
      recorded ≤ areaUpper * deliveryUpper * releaseUpper * stockUpper + offsetUpper := by
  have deliveryNonnegative' := deliveryNonnegative.trans deliveryBand.1
  have releaseNonnegative' := releaseNonnegative.trans releaseBand.1
  have areaNonnegative' := areaNonnegative.trans areaBand.1
  have productLow := mul_le_mul areaBand.1 deliveryBand.1 deliveryNonnegative areaNonnegative'
  have productHigh := mul_le_mul areaBand.2 deliveryBand.2 deliveryNonnegative'
    (areaNonnegative'.trans areaBand.2)
  have productNonnegative := mul_nonneg areaNonnegative' deliveryNonnegative'
  have productReleaseLow := mul_le_mul productLow releaseBand.1 releaseNonnegative productNonnegative
  have productReleaseHigh := mul_le_mul productHigh releaseBand.2 releaseNonnegative'
    (productNonnegative.trans productHigh)
  have conversionNonnegative := mul_nonneg productNonnegative releaseNonnegative'
  rw [pointLaw]
  exact ⟨add_le_add (mul_le_mul productReleaseLow (max_le stockNonnegative stockBand.1)
      (le_max_left _ _) conversionNonnegative) errorBand.1,
    add_le_add (mul_le_mul productReleaseHigh stockBand.2 stockNonnegative
      (conversionNonnegative.trans productReleaseHigh)) errorBand.2⟩

#print axioms terminal_rate_band
#print axioms forward_increment_of_integrated_rate
#print axioms transport_forward
#print axioms transport_backward
#print axioms consecutive_increment_band
#print axioms signed_clock_increment_band
#print axioms translated_clock_covered
#print axioms common_clock_preserves_order
#print axioms point_outlet_with_signed_error

end GeoLean.Numerics.PointOutletEnvelope

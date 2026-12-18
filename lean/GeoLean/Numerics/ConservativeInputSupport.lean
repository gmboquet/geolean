import GeoLean.Numerics.ConservativeCompartmentSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Bounds for added compartment inventory and outlet transport when a
nonnegative source has a known amount and unknown timing. Positivity, mass
conservation and the integral representation of the actual propagator
remain explicit premises of the physical application. -/

namespace GeoLean.Numerics.ConservativeInputSupport

open MeasureTheory ConservativeCompartmentSeries
open scoped BigOperators

section FiniteInventory

variable {Cell : Type*} [Fintype Cell]

theorem transition_l1_contraction (kernel : Cell → Cell → ℝ) (state : Cell → ℝ)
    (positive : ∀ i j, 0 ≤ kernel i j) (stochastic : ∀ j, ∑ i, kernel i j = 1) :
    (∑ i, |transition kernel state i|) ≤ ∑ i, |state i| := by
  calc
    _ ≤ ∑ i, transition kernel (fun j => |state j|) i := by
      apply Finset.sum_le_sum
      intro i _
      simp only [transition]
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (positive i j)])
    _ = _ := transition_conserves _ _ stochastic

/-- A unit allocation counts the absolute source-intensity change once. -/
theorem allocated_input_l1 (allocation : Cell → ℝ) (delta : ℝ)
    (positive : ∀ j, 0 ≤ allocation j) (total : ∑ j, allocation j = 1) :
    (∑ i, |delta * allocation i|) = |delta| := by
  calc
    _ = ∑ i, |delta| * allocation i :=
      Finset.sum_congr rfl (fun i _ => by rw [abs_mul, abs_of_nonneg (positive i)])
    _ = _ := by rw [← Finset.mul_sum, total, mul_one]

/-- The kernel is the response at one evaluation time to source introduced
at each point of the elapsed support. Its coordinate sum remains one. -/
theorem source_excess_inventory (kernel : Cell → ℝ → ℝ) (source : ℝ → ℝ) (a b : ℝ)
    (ordered : a ≤ b) (positive : ∀ i t, t ∈ Set.Icc a b → 0 ≤ kernel i t)
    (sourcePositive : ∀ t, t ∈ Set.Icc a b → 0 ≤ source t)
    (stochastic : ∀ t, t ∈ Set.Icc a b → ∑ i, kernel i t = 1)
    (integrable : ∀ i, IntervalIntegrable (fun t => kernel i t * source t) volume a b) :
    (∀ i, 0 ≤ ∫ t in a..b, kernel i t * source t) ∧
    (∑ i, ∫ t in a..b, kernel i t * source t) = ∫ t in a..b, source t := by
  refine ⟨fun i => intervalIntegral.integral_nonneg ordered
    (fun t ht => mul_nonneg (positive i t ht) (sourcePositive t ht)), ?_⟩
  rw [← intervalIntegral.integral_finset_sum (fun i _ => integrable i)]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le ordered] at ht
  change (∑ i, kernel i t * source t) = source t
  rw [← Finset.sum_mul, stochastic t ht, one_mul]

theorem excess_coordinate_le_amount (state : Cell → ℝ) (amount : ℝ)
    (nonnegative : ∀ i, 0 ≤ state i) (budget : ∑ i, state i ≤ amount) (i : Cell) :
    0 ≤ state i ∧ state i ≤ amount :=
  ⟨nonnegative i, (Finset.single_le_sum (fun j _ => nonnegative j) (Finset.mem_univ i)).trans budget⟩

end FiniteInventory

/-- Compare two nonnegative excess trajectories from the same dry reference.
The two wet trajectories may have different response operators. -/
theorem paired_excess_difference {dry first second firstUpper secondUpper : ℝ}
    (firstLow : dry ≤ first) (secondLow : dry ≤ second)
    (firstHigh : first ≤ dry + firstUpper) (secondHigh : second ≤ dry + secondUpper) :
    -secondUpper ≤ first - second ∧ first - second ≤ firstUpper := by
  constructor <;> linarith

/-- The reservoir starts with zero excess. Its excess is bounded both by
the common source budget and by integrated inflow with losses omitted. -/
theorem excess_stock_bound (stock amount inflowRate elapsed : ℝ) (flow : ℝ → ℝ)
    (clock : 0 ≤ elapsed) (stockPositive : 0 ≤ stock) (sourceCap : stock ≤ amount)
    (integrable : IntervalIntegrable flow volume 0 elapsed)
    (ceiling : ∀ u, u ∈ Set.Icc 0 elapsed → flow u ≤ inflowRate * amount)
    (balance : stock ≤ ∫ u in (0 : ℝ)..elapsed, flow u) :
    0 ≤ stock ∧ stock ≤ min amount (inflowRate * amount * elapsed) := by
  have hi := intervalIntegral.integral_mono_on clock integrable
    (g := fun _ => inflowRate * amount) intervalIntegrable_const ceiling
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm elapsed] at hi
  exact ⟨stockPositive, le_min sourceCap (balance.trans hi)⟩

/-- Two upstream stocks share one input budget, so use the larger of their
release rates, with no separate copy of that budget for each stock. -/
theorem paired_inflow_rate_bound {left right a b amount : ℝ}
    (leftPositive : 0 ≤ left) (rightPositive : 0 ≤ right) (aPositive : 0 ≤ a)
    (budget : left + right ≤ amount) :
    a * left + b * right ≤ max a b * amount := by
  calc
    _ ≤ max a b * left + max a b * right := by
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left a b) leftPositive)
        (mul_le_mul_of_nonneg_right (le_max_right a b) rightPositive)
    _ = max a b * (left + right) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left budget (aPositive.trans (le_max_left a b))

private theorem clippedRate_continuous (gain : ℝ) : Continuous (fun t : ℝ => min 1 (gain * t)) :=
  continuous_const.min (continuous_const.mul continuous_id)

/-- The clipped rate switches at the reciprocal of the positive gain.
This exact formula covers elapsed windows on either side or across it. -/
theorem clipped_rate_integral (gain a b : ℝ) (positive : 0 < gain) (ordered : a ≤ b) :
    (∫ t in a..b, min 1 (gain * t)) =
      gain * ((min b (1 / gain)) ^ 2 - (min a (1 / gain)) ^ 2) / 2 +
        (max b (1 / gain) - max a (1 / gain)) := by
  let switch := 1 / gain
  have gainSwitch : gain * switch = 1 := by
    dsimp [switch]
    field_simp [positive.ne']
  have lower {x y : ℝ} (hxy : x ≤ y) (hEnd : y ≤ switch) :
      (∫ t in x..y, min 1 (gain * t)) = gain * (y ^ 2 - x ^ 2) / 2 := by
    calc
      _ = ∫ t in x..y, gain * t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hxy] at ht
        exact min_eq_right
          ((mul_le_mul_of_nonneg_left (ht.2.trans hEnd) positive.le).trans_eq gainSwitch)
      _ = _ := by rw [intervalIntegral.integral_const_mul, integral_id] <;> ring
  have upper {x y : ℝ} (hxy : x ≤ y) (hStart : switch ≤ x) :
      (∫ t in x..y, min 1 (gain * t)) = y - x := by
    calc
      _ = ∫ t in x..y, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hxy] at ht
        exact min_eq_left
          (gainSwitch.symm.trans_le (mul_le_mul_of_nonneg_left (hStart.trans ht.1) positive.le))
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  change _ = gain * ((min b switch) ^ 2 - (min a switch) ^ 2) / 2 +
    (max b switch - max a switch)
  by_cases before : b ≤ switch
  · rw [lower ordered before, min_eq_left before, min_eq_left (ordered.trans before),
      max_eq_right before, max_eq_right (ordered.trans before)] <;> ring
  by_cases after : switch ≤ a
  · rw [upper ordered after, min_eq_right (after.trans ordered), min_eq_right after,
      max_eq_left (after.trans ordered), max_eq_left after] <;> ring
  have left : a ≤ switch := le_of_lt (lt_of_not_ge after)
  have right : switch ≤ b := le_of_lt (lt_of_not_ge before)
  rw [← intervalIntegral.integral_add_adjacent_intervals
        ((clippedRate_continuous gain).intervalIntegrable a switch)
        ((clippedRate_continuous gain).intervalIntegrable switch b),
    lower left le_rfl, upper right le_rfl, min_eq_right right, min_eq_left left,
    max_eq_left right, max_eq_right left]

/-- Bound added outlet volume over a subwindow with elapsed time still
measured from the introduction of the current unknown source. -/
theorem outlet_excess_bound (stock : ℝ → ℝ) (gain amount release a b : ℝ)
    (ordered : a ≤ b) (amountPositive : 0 ≤ amount) (releasePositive : 0 ≤ release)
    (integrable : IntervalIntegrable stock volume a b)
    (nonnegative : ∀ t, t ∈ Set.Icc a b → 0 ≤ stock t)
    (upper : ∀ t, t ∈ Set.Icc a b → stock t ≤ min amount (gain * amount * t)) :
    0 ≤ (∫ t in a..b, release * stock t) ∧
    (∫ t in a..b, release * stock t) ≤ release * amount * ∫ t in a..b, min 1 (gain * t) := by
  constructor
  · exact intervalIntegral.integral_nonneg ordered
      (fun t ht => mul_nonneg releasePositive (nonnegative t ht))
  · have bound : (∫ t in a..b, stock t) ≤ ∫ t in a..b, amount * min 1 (gain * t) := by
      apply intervalIntegral.integral_mono_on ordered integrable
        ((continuous_const.mul (clippedRate_continuous gain)).intervalIntegrable _ _)
      intro t ht
      rw [mul_min_of_nonneg _ _ amountPositive, mul_one,
        show amount * (gain * t) = gain * amount * t by ring]
      exact upper t ht
    rw [intervalIntegral.integral_const_mul] at bound
    rw [intervalIntegral.integral_const_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left bound releasePositive

/-- Only a fixed share of total terminal transport reaches the observed
outlet. Subtracting any earlier nonnegative release preserves that cap. -/
theorem delivered_subwindow_cap {released spent transport fraction amount : ℝ}
    (spentPositive : 0 ≤ spent) (fractionPositive : 0 ≤ fraction)
    (split : released = fraction * transport) (budget : transport ≤ amount) :
    released - spent ≤ fraction * amount := by
  calc
    _ ≤ released := sub_le_self _ spentPositive
    _ = _ := split
    _ ≤ _ := mul_le_mul_of_nonneg_left budget fractionPositive

#print axioms transition_l1_contraction
#print axioms allocated_input_l1
#print axioms source_excess_inventory
#print axioms excess_coordinate_le_amount
#print axioms paired_excess_difference
#print axioms excess_stock_bound
#print axioms paired_inflow_rate_bound
#print axioms clipped_rate_integral
#print axioms outlet_excess_bound
#print axioms delivered_subwindow_cap

end GeoLean.Numerics.ConservativeInputSupport

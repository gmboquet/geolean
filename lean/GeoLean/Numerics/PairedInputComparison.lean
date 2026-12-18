import GeoLean.Numerics.ConservativeCompartmentSeries
import Mathlib.Topology.Order.OrderClosed

/-! A shared total constrains its prefix and remainder together. Ordered
compartment iterates preserve a nonnegative input increment. The comparison
of continuous solutions needs their identification as limits of aligned
approximants. -/

namespace GeoLean.Numerics.PairedInputComparison

open ConservativeCompartmentSeries
open scoped BigOperators Topology

def InSplitBand
    (prefixLower prefixUpper totalLower totalUpper firstShare total : ℝ) : Prop :=
  prefixLower ≤ firstShare ∧ firstShare ≤ prefixUpper ∧ totalLower ≤ total ∧
    total ≤ totalUpper ∧ firstShare ≤ total

theorem ordered_split_remainder_bounds
    {prefixLower prefixUpper totalLower totalUpper firstShare total : ℝ}
    (admitted : InSplitBand prefixLower prefixUpper totalLower totalUpper firstShare total) :
    max 0 (totalLower - prefixUpper) ≤ total - firstShare ∧
      total - firstShare ≤ totalUpper - prefixLower := by
  rcases admitted with ⟨hp₀, hp₁, ht₀, ht₁, hp⟩
  exact ⟨max_le (sub_nonneg.mpr hp) (by linarith), by linarith⟩

/-- Intersect the total band with independently bounded shares, then retain
all feasible second values on a selected first-share interval. -/
theorem constrained_split_box
    {a b c d lo hi left right first second : ℝ}
    (firstLow : a ≤ first) (firstHigh : first ≤ b)
    (secondLow : c ≤ second) (secondHigh : second ≤ d)
    (sumLow : lo ≤ first + second) (sumHigh : first + second ≤ hi)
    (leftCovered : left ≤ first) (rightCovered : first ≤ right) :
    max a (lo - d) ≤ first ∧ first ≤ min b (hi - c) ∧
      max c (lo - right) ≤ second ∧ second ≤ min d (hi - left) := by
  exact ⟨max_le firstLow (by linarith), le_min firstHigh (by linarith),
    max_le secondLow (by linarith), le_min secondHigh (by linarith)⟩

/-- Both bounds apply to the same range constraints. The two endpoints may
be attained at different feasible pairs. -/
theorem ordered_split_remainder_attained
    {prefixLower prefixUpper totalLower totalUpper : ℝ}
    (prefixOrdered : prefixLower ≤ prefixUpper) (totalOrdered : totalLower ≤ totalUpper)
    (feasible : prefixLower ≤ totalUpper) :
    (∃ firstShare total, InSplitBand prefixLower prefixUpper totalLower totalUpper firstShare total ∧
      total - firstShare = max 0 (totalLower - prefixUpper)) ∧
    (∃ firstShare total, InSplitBand prefixLower prefixUpper totalLower totalUpper firstShare total ∧
      total - firstShare = totalUpper - prefixLower) := by
  constructor
  · let firstShare := min prefixUpper totalUpper
    let total := max totalLower firstShare
    have hpUpper : firstShare ≤ prefixUpper := min_le_left _ _
    have hpTotal : firstShare ≤ totalUpper := min_le_right _ _
    refine ⟨firstShare, total, ⟨le_min prefixOrdered feasible, hpUpper, le_max_left _ _,
      max_le totalOrdered hpTotal, le_max_right _ _⟩, ?_⟩
    dsimp [total, firstShare]
    rcases le_total prefixUpper totalUpper with hp | hp
    · rw [min_eq_left hp]
      rcases le_total totalLower prefixUpper with ht | ht
      · rw [max_eq_right ht, max_eq_left (sub_nonpos.mpr ht), sub_self]
      · rw [max_eq_left ht, max_eq_right (sub_nonneg.mpr ht)]
    · rw [min_eq_right hp, max_eq_right totalOrdered,
        max_eq_left (sub_nonpos.mpr (totalOrdered.trans hp)), sub_self]
  · exact ⟨prefixLower, totalUpper,
      ⟨le_rfl, prefixOrdered, totalOrdered, le_rfl, feasible⟩, rfl⟩

/-- Keep common boundary values, including the degenerate point band. -/
theorem closed_band_covered_by_quarters {a b x : ℝ} (h₀ : a ≤ x) (h₁ : x ≤ b) :
    ∃ n : Fin 4, a + (n.val : ℝ) * (b - a) / 4 ≤ x ∧
      x ≤ a + ((n.val : ℝ) + 1) * (b - a) / 4 := by
  by_cases hFirst : x ≤ a + (b - a) / 4
  · refine ⟨⟨0, by decide⟩, ?_, ?_⟩ <;> norm_num <;> linarith
  by_cases hSecond : x ≤ a + 2 * (b - a) / 4
  · refine ⟨⟨1, by decide⟩, ?_, ?_⟩ <;> norm_num <;> linarith
  by_cases hThird : x ≤ a + 3 * (b - a) / 4
  · refine ⟨⟨2, by decide⟩, ?_, ?_⟩ <;> norm_num <;> linarith
  · refine ⟨⟨3, by decide⟩, ?_, ?_⟩ <;> norm_num <;> linarith

/-- A capacity-limited diversion produces a nonnegative partition of each
additional unit of forcing. -/
theorem nonnegative_capacity_split
    {capacity stored direct : ℝ}
    (hCapacity : 0 < capacity) (hStored : 0 ≤ stored) (hCap : stored ≤ capacity)
    (hDirect₀ : 0 ≤ direct) (hDirect₁ : direct ≤ 1) :
    0 ≤ (1 - direct) * (1 - stored / capacity) ∧
    0 ≤ direct + (1 - direct) * (stored / capacity) ∧
    (1 - direct) * (1 - stored / capacity) +
      (direct + (1 - direct) * (stored / capacity)) = 1 := by
  have occupancy₀ : 0 ≤ stored / capacity := div_nonneg hStored hCapacity.le
  have occupancy₁ : stored / capacity ≤ 1 :=
    (div_le_iff₀ hCapacity).2 (by simpa only [one_mul] using hCap)
  have bypass : 0 ≤ 1 - direct := sub_nonneg.mpr hDirect₁
  refine ⟨mul_nonneg bypass (sub_nonneg.mpr occupancy₁),
    add_nonneg hDirect₀ (mul_nonneg bypass occupancy₀), ?_⟩
  ring

section FiniteInventory

variable {Cell : Type*} [Fintype Cell]

theorem transition_monotone
    (kernel : Cell → Cell → ℝ) (low high : Cell → ℝ)
    (positive : ∀ i j, 0 ≤ kernel i j) (ordered : ∀ i, low i ≤ high i) (i : Cell) :
    transition kernel low i ≤ transition kernel high i := by
  unfold transition
  exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (ordered j) (positive i j))

/-- Compare two aligned positive schemes. The same-state increment is
checked on the lower iterate before the upper kernel transports the
previous nonnegative state difference. -/
theorem ordered_affine_iterates
    (lowKernel highKernel : Cell → Cell → ℝ)
    (lowOpening highOpening lowAddition highAddition : Cell → ℝ)
    (highPositive : ∀ i j, 0 ≤ highKernel i j)
    (openingOrdered : ∀ i, lowOpening i ≤ highOpening i)
    (increment : ∀ n i,
      let state := iterate lowKernel lowOpening lowAddition n
      transition lowKernel state i + lowAddition i ≤
        transition highKernel state i + highAddition i) :
    ∀ n i, iterate lowKernel lowOpening lowAddition n i ≤
      iterate highKernel highOpening highAddition n i := by
  intro n
  induction n with
  | zero => exact openingOrdered
  | succ n ih =>
    intro i
    simp only [iterate]
    exact (increment n i).trans
      (add_le_add_right (transition_monotone highKernel _ _ highPositive ih i) _)

end FiniteInventory

/-- Nonnegative common weights preserve the order of aligned finite
series approximants. -/
theorem ordered_weighted_iterates
    (indices : Finset ℕ) (weights low high : ℕ → ℝ)
    (positive : ∀ k ∈ indices, 0 ≤ weights k)
    (ordered : ∀ k ∈ indices, low k ≤ high k) :
    (∑ k ∈ indices, weights k * low k) ≤ ∑ k ∈ indices, weights k * high k := by
  exact Finset.sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left (ordered k hk) (positive k hk))

/-- Order transfers to identified limits, with convergence supplied by the
caller for the actual paired model and numerical scheme. -/
theorem ordered_limits
    {low high : ℕ → ℝ} {lowLimit highLimit : ℝ}
    (lowConverges : Filter.Tendsto low Filter.atTop (𝓝 lowLimit))
    (highConverges : Filter.Tendsto high Filter.atTop (𝓝 highLimit))
    (ordered : ∀ n, low n ≤ high n) : lowLimit ≤ highLimit :=
  le_of_tendsto_of_tendsto' lowConverges highConverges ordered

#print axioms constrained_split_box
#print axioms ordered_split_remainder_bounds
#print axioms ordered_split_remainder_attained
#print axioms closed_band_covered_by_quarters
#print axioms nonnegative_capacity_split
#print axioms ordered_affine_iterates
#print axioms ordered_weighted_iterates
#print axioms ordered_limits

end GeoLean.Numerics.PairedInputComparison

import GeoLean.Numerics.SupportFrontTransfer
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic

/-!
# Signed weak balances and uniform convergence of suffix inventories

The suffix is taken after a cut on a common physical support. Integrate any
transverse measure into the line density and any face measure into the flux.
Rates admit separate time partitions provided they cover the same interval.
The convergence result requires cumulative interface and source defects to
vanish uniformly. It does not require pointwise density or velocity bounds.
-/

namespace GeoLean.Numerics.ConservativeTailDifference

open Filter Set
open scoped BigOperators Topology

/-- Sum a contiguous tail roster numbered from the cut. Internal integrated
face fluxes cancel. Positive flux is directed toward the right of the cut. -/
theorem cut_balance_of_local_updates (cells : ℕ) (inventoryChange flux source : ℕ → ℝ)
    (cellLaw : ∀ i ∈ Finset.range cells,
      inventoryChange i = flux i - flux (i + 1) + source i) :
    (∑ i ∈ Finset.range cells, inventoryChange i) =
      flux 0 - flux cells + ∑ i ∈ Finset.range cells, source i := by
  calc
    _ = ∑ i ∈ Finset.range cells, (-(flux (i + 1) - flux i) + source i) :=
      Finset.sum_congr rfl (fun i hi => by rw [cellLaw i hi]; ring)
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_range_sub]; ring

/-- Sum signed oriented face transfers over cell weights. The faces can
include external boundary faces and the weights can describe a footprint
with gaps. The inner weighted incidence is the remaining face coefficient. -/
theorem sum_weighted_face_fluxes {Cell Face : Type*}
    (cells : Finset Cell) (faces : Finset Face) (weight : Cell → ℝ)
    (incidence : Cell → Face → ℝ) (flux : Face → ℝ) :
    (∑ i ∈ cells, weight i * (∑ f ∈ faces, incidence i f * flux f)) =
      ∑ f ∈ faces, (∑ i ∈ cells, weight i * incidence i f) * flux f := by
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- An internal face between equally weighted cells cancels, independent
of the sign of its integrated transport. -/
theorem internal_face_cancels_at_equal_weights {minus plus flux : ℝ} (same : minus = plus) :
    -minus * flux + plus * flux = 0 := by
  rw [same]
  ring

/-- A rate integral represented on an admitted finite partition. A weight
can be the duration of a step whose rate is averaged over that support. -/
noncomputable def integratedRate {ι : Type*}
    (steps : Finset ι) (weight rate : ι → ℝ) : ℝ :=
  ∑ i ∈ steps, weight i * rate i

/-- On a common partition the difference of integrated rates is the
weighted integral of their signed differences. -/
theorem integrated_rate_difference {ι : Type*} (steps : Finset ι)
    (weight coarse fine : ι → ℝ) :
    integratedRate steps weight fine - integratedRate steps weight coarse =
      integratedRate steps weight (fun i => fine i - coarse i) := by
  simp only [integratedRate, mul_sub, Finset.sum_sub_distrib]

/-- Subtract the weak balances on the same physical cut and elapsed support.
Each interface term is signed net inward flux, and each source term is
signed net gain. The two resolutions can use distinct time partitions. -/
theorem signed_weak_balance_difference {ι κ : Type*}
    (coarseSteps : Finset ι) (fineSteps : Finset κ)
    (coarseWeight coarseInterface coarseSource : ι → ℝ)
    (fineWeight fineInterface fineSource : κ → ℝ)
    {coarseStart coarseFinish fineStart fineFinish : ℝ}
    (coarseBalance : coarseFinish - coarseStart =
      integratedRate coarseSteps coarseWeight coarseInterface +
        integratedRate coarseSteps coarseWeight coarseSource)
    (fineBalance : fineFinish - fineStart =
      integratedRate fineSteps fineWeight fineInterface +
        integratedRate fineSteps fineWeight fineSource) :
    fineFinish - coarseFinish = fineStart - coarseStart +
      (integratedRate fineSteps fineWeight fineInterface -
        integratedRate coarseSteps coarseWeight coarseInterface) +
      (integratedRate fineSteps fineWeight fineSource -
        integratedRate coarseSteps coarseWeight coarseSource) := by
  linarith only [fineBalance, coarseBalance]

/-- The signed extrema of an affine edge interpolation are at the edges. -/
theorem affine_edge_bounds {left right weight : ℝ}
    (weightNonnegative : 0 ≤ weight) (weightAtMostOne : weight ≤ 1) :
    min left right ≤ (1 - weight) * left + weight * right ∧
      (1 - weight) * left + weight * right ≤ max left right := by
  have complement : 0 ≤ 1 - weight := sub_nonneg.mpr weightAtMostOne
  constructor
  · calc
      _ = (1 - weight) * min left right + weight * min left right := by ring
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (min_le_left _ _) complement)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) weightNonnegative)
  · calc
      _ ≤ (1 - weight) * max left right + weight * max left right :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) complement)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) weightNonnegative)
      _ = _ := by ring

/-- If the density difference is constant on a cell, an interior cut drops
the signed stock on the discarded length. The recurrence for the left edge
matches the weighted suffix sum on the common mesh. -/
theorem interior_cut_between_edge_errors {left right width offset densityDifference : ℝ}
    (widthPositive : 0 < width) (offsetNonnegative : 0 ≤ offset) (offsetWithin : offset ≤ width)
    (leftInventory : left = right + width * densityDifference) :
    min left right ≤ right + (width - offset) * densityDifference ∧
      right + (width - offset) * densityDifference ≤ max left right := by
  have interpolation :
      right + (width - offset) * densityDifference =
        (1 - offset / width) * left + (offset / width) * right := by
    calc
      _ = right + (width - (offset / width) * width) * densityDifference := by
        rw [div_mul_cancel₀ _ widthPositive.ne']
      _ = _ := by rw [leftInventory]; ring
  rw [interpolation]
  exact affine_edge_bounds (div_nonneg offsetNonnegative widthPositive.le)
    ((div_le_iff₀ widthPositive).2 (by simpa only [one_mul] using offsetWithin))

/-- Envelopes for the opening error and cumulative signed flux and source
defects bound the absolute tail error at the specified cut and time. -/
theorem weak_tail_absolute_error_le
    {error opening interface source openingCap interfaceCap sourceCap : ℝ}
    (balance : error = opening + interface + source)
    (initialBound : |opening| ≤ openingCap) (interfaceBound : |interface| ≤ interfaceCap)
    (sourceBound : |source| ≤ sourceCap) :
    |error| ≤ openingCap + interfaceCap + sourceCap := by
  rw [balance]
  exact (abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add initialBound interfaceBound)) sourceBound)

/-- Uniform vanishing of the opening error and the two cumulative defects
gives uniform convergence of the physical suffix observables. Choose
`Cut` to include both spatial cuts and evaluation times for a spacetime
conclusion. The reference and weak balances must describe the same support. -/
theorem uniform_tail_convergence_of_vanishing_defects {Cut : Type*}
    (reference : Cut → ℝ) (numerical opening interface source : ℕ → Cut → ℝ)
    (openingCap interfaceCap sourceCap : ℕ → ℝ)
    (balance : ∀ n x, numerical n x - reference x = opening n x + interface n x + source n x)
    (openingBound : ∀ n x, |opening n x| ≤ openingCap n)
    (interfaceBound : ∀ n x, |interface n x| ≤ interfaceCap n)
    (sourceBound : ∀ n x, |source n x| ≤ sourceCap n)
    (initialVanish : Tendsto openingCap atTop (𝓝 0))
    (interfaceVanish : Tendsto interfaceCap atTop (𝓝 0))
    (sourceVanish : Tendsto sourceCap atTop (𝓝 0)) :
    TendstoUniformly numerical reference atTop := by
  have total : Tendsto (fun n => openingCap n + interfaceCap n + sourceCap n) atTop (𝓝 0) := by
    simpa only [add_zero] using (initialVanish.add interfaceVanish).add sourceVanish
  apply Metric.tendstoUniformly_iff.mpr
  intro tolerance tolerancePositive
  obtain ⟨N, smallFrom⟩ := Metric.tendsto_atTop.mp total tolerance tolerancePositive
  refine eventually_atTop.mpr ⟨N, fun n hn x => ?_⟩
  have small : |openingCap n + interfaceCap n + sourceCap n| < tolerance := by
    simpa only [Real.dist_eq, sub_zero] using smallFrom n hn
  rw [dist_comm, Real.dist_eq]
  exact (weak_tail_absolute_error_le (balance n x) (openingBound n x)
    (interfaceBound n x) (sourceBound n x)).trans_lt ((le_abs_self _).trans_lt small)

/-- A fixed threshold has stable reported positions when the reference
strictly straddles it in each neighborhood. Strict separation is a premise
for this transfer, including in the presence of dry gaps and plateaus. -/
theorem separated_threshold_convergence {domain : Set ℝ}
    {reference : ℝ → ℝ} {numerical : ℕ → ℝ → ℝ} {position : ℕ → ℝ} {front level : ℝ}
    (close : TendstoUniformlyOn numerical reference atTop domain)
    (decreasing : ∀ n, AntitoneOn (numerical n) domain)
    (positionWithin : ∀ n, position n ∈ domain)
    (root : ∀ n, numerical n (position n) = level)
    (separated : ∀ tolerance > 0, ∃ left right,
      left ∈ domain ∧ right ∈ domain ∧ left ∈ Ioo (front - tolerance) front ∧
        right ∈ Ioo front (front + tolerance) ∧ level < reference left ∧ reference right < level) :
    Tendsto position atTop (𝓝 front) := by
  apply Metric.tendsto_atTop.mpr
  intro tolerance tolerancePositive
  obtain ⟨left, right, leftIn, rightIn, leftClose, rightClose, leftSign, rightSign⟩ :=
    separated tolerance tolerancePositive
  let gap := min (reference left - level) (level - reference right)
  have gapPositive : 0 < gap := lt_min (sub_pos.mpr leftSign) (sub_pos.mpr rightSign)
  have gapLeft : gap ≤ reference left - level := min_le_left _ _
  have gapRight : gap ≤ level - reference right := min_le_right _ _
  obtain ⟨N, smallFrom⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp close gap gapPositive)
  refine ⟨N, fun n hn => ?_⟩
  have leftError := smallFrom n hn left leftIn
  have rightError := smallFrom n hn right rightIn
  rw [Real.dist_eq] at leftError rightError
  have leftComputed : level < numerical n left := by
    have upper := (abs_lt.mp leftError).2
    linarith only [upper, gapLeft]
  have rightComputed : numerical n right < level := by
    have lower := (abs_lt.mp rightError).1
    linarith only [lower, gapRight]
  obtain ⟨before, after⟩ :=
    SupportFrontTransfer.threshold_root_in_window (decreasing n) (root n) leftIn rightIn
      (positionWithin n) leftComputed rightComputed
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [leftClose.1, rightClose.2, before, after]

end GeoLean.Numerics.ConservativeTailDifference

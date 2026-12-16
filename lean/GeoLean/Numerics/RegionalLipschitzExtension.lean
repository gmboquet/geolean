import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Order.Interval.Set.Basic

/-! Exact scalar extension for a regional inverse witness on a feature pseudometric. -/

namespace GeoLean.Numerics.RegionalLipschitzExtension

open Set
open scoped NNReal

variable {X ι : Type*} [PseudoMetricSpace X]

/-- The absolute pairwise form of the signed regional inverse inequalities.
The index type can enumerate a finite donor and target roster. -/
def PairwiseCompatible (L : ℝ≥0) (feature : ι → X) (value : ι → ℝ) : Prop :=
  ∀ i j, |value i - value j| ≤ (L : ℝ) * dist (feature i) (feature j)

theorem compatible_iff_symmetric_bounds (L : ℝ≥0) (feature : ι → X) (value : ι → ℝ) :
    PairwiseCompatible L feature value ↔ ∀ i j,
      value i - value j ≤ (L : ℝ) * dist (feature i) (feature j) ∧
      value j - value i ≤ (L : ℝ) * dist (feature i) (feature j) := by
  constructor
  · intro compatible i j
    obtain ⟨lower, upper⟩ := abs_le.mp (compatible i j)
    exact ⟨upper, by simpa only [neg_sub, neg_neg] using neg_le_neg lower⟩
  · intro symmetric i j
    obtain ⟨upper, lower⟩ := symmetric i j
    exact abs_le.mpr ⟨by simpa only [neg_sub] using neg_le_neg lower, upper⟩

/-- Zero pseudodistance forces equal fitted values even at distinct site labels. -/
theorem values_eq_of_zero_distance {L : ℝ≥0} {feature : ι → X} {value : ι → ℝ}
    (compatible : PairwiseCompatible L feature value) (i j : ι)
    (zeroDistance : dist (feature i) (feature j) = 0) : value i = value j := by
  have bound := compatible i j
  rw [zeroDistance, mul_zero] at bound
  exact sub_eq_zero.mp (abs_nonpos_iff.mp bound)

private noncomputable def rangeValues (feature : ι → X) (value : ι → ℝ) (x : X) : ℝ := by
  classical
  exact if witness : ∃ i, feature i = x then value (Classical.choose witness) else 0

private theorem rangeValues_at {L : ℝ≥0} {feature : ι → X} {value : ι → ℝ}
    (compatible : PairwiseCompatible L feature value) (i : ι) :
    rangeValues feature value (feature i) = value i := by
  classical
  have witness : ∃ j, feature j = feature i := ⟨i, rfl⟩
  rw [rangeValues, dif_pos witness]
  apply values_eq_of_zero_distance compatible
  rw [Classical.choose_spec witness, dist_self]

/-- The finite inverse witness extends precisely when its pairwise constraints hold. -/
theorem compatible_iff_extension (L : ℝ≥0) (feature : ι → X) (value : ι → ℝ) :
    PairwiseCompatible L feature value ↔
      ∃ field : X → ℝ, LipschitzWith L field ∧ ∀ i, field (feature i) = value i := by
  constructor
  · intro compatible
    have lip : LipschitzOnWith L (rangeValues feature value) (range feature) := by
      apply lipschitzOnWith_iff_dist_le_mul.mpr
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      simpa only [Real.dist_eq, rangeValues_at compatible i, rangeValues_at compatible j]
        using compatible i j
    obtain ⟨field, fieldLip, agrees⟩ := lip.extend_real
    refine ⟨field, fieldLip, fun i => ?_⟩
    exact (agrees (mem_range_self (f := feature) i)).symm.trans (rangeValues_at compatible i)
  · rintro ⟨field, lip, agrees⟩ i j
    simpa only [Real.dist_eq, agrees i, agrees j] using lip.dist_le_mul (feature i) (feature j)

/-- Clamping to the same real interval preserves the interpolating values
and the Lipschitz bound. This is a scalar prior on the whole feature space. -/
theorem bounded_extension_iff (L : ℝ≥0) (feature : ι → X) (value : ι → ℝ)
    {lower upper : ℝ} (ordered : lower ≤ upper) :
    (PairwiseCompatible L feature value ∧ ∀ i, value i ∈ Icc lower upper) ↔
      ∃ field : X → ℝ, LipschitzWith L field ∧ (∀ i, field (feature i) = value i) ∧
        ∀ x, field x ∈ Icc lower upper := by
  constructor
  · rintro ⟨compatible, prior⟩
    obtain ⟨field, lip, agrees⟩ := (compatible_iff_extension L feature value).mp compatible
    refine ⟨fun x => max lower (min (field x) upper), (lip.min_const upper).const_max lower, ?_, ?_⟩
    · intro i
      rw [agrees i, min_eq_left (prior i).2, max_eq_right (prior i).1]
    · intro x
      exact ⟨le_max_left _ _, max_le ordered (min_le_right _ _)⟩
  · rintro ⟨field, lip, agrees, prior⟩
    refine ⟨(compatible_iff_extension L feature value).mpr ⟨field, lip, agrees⟩, ?_⟩
    intro i
    simpa only [agrees i] using prior (feature i)

end GeoLean.Numerics.RegionalLipschitzExtension

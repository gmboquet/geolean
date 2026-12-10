import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Weighted empirical quantiles of finite ensembles

At a positive cumulative-mass target, the quantile is the first support
value whose cumulative mass reaches the target. Indexing weights by
member keeps the contributions of tied values. The target can be a
probability when the weights have been normalized to sum to one.
-/

namespace GeoLean.Statistics.WeightedEmpiricalQuantile

open scoped BigOperators

variable {Member : Type*} [Fintype Member]

noncomputable def cumulative (weights values : Member → ℝ) (atMost : ℝ) : ℝ := by
  classical
  exact ∑ i ∈ Finset.univ.filter (fun i => values i ≤ atMost), weights i

noncomputable def below (weights values : Member → ℝ) (lessThan : ℝ) : ℝ := by
  classical
  exact ∑ i ∈ Finset.univ.filter (fun i => values i < lessThan), weights i

def IsQuantile (weights values : Member → ℝ) (target value : ℝ) : Prop :=
  below weights values value < target ∧ target ≤ cumulative weights values value

theorem cumulative_le_below {weights values values' : Member → ℝ} {a b : ℝ}
    (hw : ∀ i, 0 ≤ weights i) (h : ∀ i, values i ≤ a → values' i < b) :
    cumulative weights values a ≤ below weights values' b := by
  classical
  unfold cumulative below
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, h i (Finset.mem_filter.1 hi).2⟩)
    (fun i _ _ => hw i)

theorem quantile_le_add {weights values reference : Member → ℝ}
    {target value referenceValue tolerance : ℝ} (hw : ∀ i, 0 ≤ weights i)
    (hv : IsQuantile weights values target value)
    (hr : IsQuantile weights reference target referenceValue)
    (h : ∀ i, values i ≤ reference i + tolerance) : value ≤ referenceValue + tolerance := by
  by_contra! hlt
  have hmass := cumulative_le_below hw
    (show ∀ i, reference i ≤ referenceValue → values i < value from
      fun i hi => lt_of_le_of_lt ((h i).trans (add_le_add_right hi tolerance)) hlt)
  exact (not_lt_of_ge (hr.2.trans hmass)) hv.1

theorem unique {weights values : Member → ℝ} {target a b : ℝ}
    (hw : ∀ i, 0 ≤ weights i)
    (ha : IsQuantile weights values target a) (hb : IsQuantile weights values target b) :
    a = b := by
  have hself (i : Member) : values i ≤ values i + 0 := by simp
  exact le_antisymm (by simpa using quantile_le_add hw ha hb hself)
    (by simpa using quantile_le_add hw hb ha hself)

theorem quantile_monotone {weights values reference : Member → ℝ}
    {target value referenceValue : ℝ} (hw : ∀ i, 0 ≤ weights i)
    (hv : IsQuantile weights values target value)
    (hr : IsQuantile weights reference target referenceValue)
    (h : ∀ i, values i ≤ reference i) : value ≤ referenceValue := by
  simpa using quantile_le_add (tolerance := 0) hw hv hr (by simpa using h)

theorem quantile_target_monotone {weights values : Member → ℝ}
    {target target' value value' : ℝ} (hw : ∀ i, 0 ≤ weights i)
    (hv : IsQuantile weights values target value)
    (hv' : IsQuantile weights values target' value') (ht : target ≤ target') :
    value ≤ value' := by
  by_contra! hlt
  have hmass := cumulative_le_below hw (fun i (hi : values i ≤ value') => hi.trans_lt hlt)
  exact (not_lt_of_ge (ht.trans (hv'.2.trans hmass))) hv.1

theorem quantile_abs_sub_le {weights values reference : Member → ℝ}
    {target value referenceValue tolerance : ℝ} (hw : ∀ i, 0 ≤ weights i)
    (hv : IsQuantile weights values target value)
    (hr : IsQuantile weights reference target referenceValue)
    (h : ∀ i, |values i - reference i| ≤ tolerance) : |value - referenceValue| ≤ tolerance := by
  have hupper := quantile_le_add hw hv hr (fun i => by linarith [(abs_le.1 (h i)).2])
  have hlower := quantile_le_add hw hr hv (fun i => by linarith [(abs_le.1 (h i)).1])
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem existsUnique_quantile (weights values : Member → ℝ) {target : ℝ}
    (hw : ∀ i, 0 ≤ weights i) (ht : 0 < target) (htotal : target ≤ ∑ i, weights i) :
    ∃! value, IsQuantile weights values target value := by
  classical
  have hmembers : (Finset.univ : Finset Member).Nonempty := by
    by_contra! h
    have hzero : (∑ i, weights i) = 0 := by rw [Finset.not_nonempty_iff_eq_empty.1 h]; simp
    linarith
  let support := Finset.univ.image values
  have hs : support.Nonempty := hmembers.image _
  let adequate := support.filter fun v => target ≤ cumulative weights values v
  have hfull : (Finset.univ.filter fun i => values i ≤ support.max' hs) = Finset.univ := by
    apply Finset.filter_true_of_mem
    intro i hi
    exact Finset.le_max' support _ (Finset.mem_image_of_mem _ hi)
  have ha : adequate.Nonempty := ⟨support.max' hs, Finset.mem_filter.2
    ⟨Finset.max'_mem _ hs, by simpa [cumulative, hfull] using htotal⟩⟩
  let v := adequate.min' ha
  have hreach : target ≤ cumulative weights values v :=
    (Finset.mem_filter.1 (Finset.min'_mem _ ha)).2
  have hbelow : below weights values v < target := by
    by_contra! hlt
    let earlierMembers := Finset.univ.filter fun i => values i < v
    have hb : earlierMembers.Nonempty := by
      by_contra! h
      have hzero : below weights values v = 0 := by
        unfold below
        change (∑ i ∈ earlierMembers, weights i) = 0
        rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty]
      linarith
    let earlier := earlierMembers.image values
    have he : earlier.Nonempty := hb.image _
    let u := earlier.max' he
    obtain ⟨j, hj, hju⟩ := Finset.mem_image.1 (Finset.max'_mem earlier he)
    have huj : u = values j := hju.symm
    have hus : u ∈ support := by rw [huj]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    have huv : u < v := by rw [huj]; exact (Finset.mem_filter.1 hj).2
    have hmass : below weights values v ≤ cumulative weights values u := by
      unfold below cumulative
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hw i)
      intro i hi
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        Finset.le_max' earlier _ (Finset.mem_image_of_mem values hi)⟩
    exact (not_lt_of_ge (Finset.min'_le adequate u
      (Finset.mem_filter.2 ⟨hus, hlt.trans hmass⟩))) huv
  exact ⟨v, ⟨hbelow, hreach⟩, fun _ h => unique hw h ⟨hbelow, hreach⟩⟩

noncomputable def finiteMaximum {Time : Type*} [Fintype Time] [Nonempty Time]
    (values : Time → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty values

/-- The peak of the pointwise quantile is bounded above by the quantile
of the member peaks. The two orders of aggregation need not agree. -/
theorem peak_quantile_le_quantile_peaks {Time : Type*} [Fintype Time] [Nonempty Time]
    {weights : Member → ℝ} {values : Time → Member → ℝ} {target memberPeakQuantile : ℝ}
    {pointwise : Time → ℝ} (hw : ∀ i, 0 ≤ weights i)
    (hpoint : ∀ t, IsQuantile weights (values t) target (pointwise t))
    (hpeak : IsQuantile weights (fun i => finiteMaximum (fun t => values t i))
      target memberPeakQuantile) :
    finiteMaximum pointwise ≤ memberPeakQuantile := by
  apply Finset.sup'_le
  intro t _
  exact quantile_monotone hw (hpoint t) hpeak
    (fun i => Finset.le_sup' (fun t => values t i) (Finset.mem_univ t))

end GeoLean.Statistics.WeightedEmpiricalQuantile

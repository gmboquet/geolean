import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Finite empirical quantiles with repeated samples

An order statistic is determined by the counts strictly below and at or
below its value. Equal sample values retain their multiplicity because
the filters count sample indices. Linear interpolation of two ranks is
the empirical quantile convention used by the default NumPy percentile.
-/

namespace GeoLean.Statistics.EmpiricalQuantile

open scoped BigOperators

variable {Index : Type*} [Fintype Index]

/-- The zero-based order statistic at rank `rank`. -/
def IsOrderStatistic (samples : Index → ℝ) (rank : Nat) (value : ℝ) : Prop := by
  classical
  exact (Finset.univ.filter (fun i => samples i < value)).card ≤ rank ∧
    rank < (Finset.univ.filter (fun i => samples i ≤ value)).card

private theorem orderStatistic_upper_bound {samples reference : Index → ℝ} {rank : Nat}
    {value referenceValue tolerance : ℝ}
    (hv : IsOrderStatistic samples rank value)
    (hr : IsOrderStatistic reference rank referenceValue)
    (h : ∀ i, samples i ≤ reference i + tolerance) :
    value ≤ referenceValue + tolerance := by
  classical
  by_contra! hlt
  have subset :
      Finset.univ.filter (fun i => reference i ≤ referenceValue) ⊆
        Finset.univ.filter (fun i => samples i < value) := by
    intro i hi
    have hreference := (Finset.mem_filter.1 hi).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ i, by linarith [h i]⟩
  exact (not_lt_of_ge hv.1) (hr.2.trans_le (Finset.card_le_card subset))

theorem orderStatistic_unique {samples : Index → ℝ} {rank : Nat} {x y : ℝ}
    (hx : IsOrderStatistic samples rank x) (hy : IsOrderStatistic samples rank y) : x = y := by
  have hself (i : Index) : samples i ≤ samples i + 0 := by simp
  exact le_antisymm (by simpa using orderStatistic_upper_bound hx hy hself)
    (by simpa using orderStatistic_upper_bound hy hx hself)

theorem orderStatistic_abs_sub_le {samples reference : Index → ℝ} {rank : Nat}
    {value referenceValue tolerance : ℝ}
    (hv : IsOrderStatistic samples rank value)
    (hr : IsOrderStatistic reference rank referenceValue)
    (h : ∀ i, |samples i - reference i| ≤ tolerance) :
    |value - referenceValue| ≤ tolerance := by
  apply abs_le.2
  have upper : value ≤ referenceValue + tolerance :=
    orderStatistic_upper_bound hv hr (fun i => by linarith [(abs_le.1 (h i)).2])
  have lower : referenceValue ≤ value + tolerance :=
    orderStatistic_upper_bound hr hv (fun i => by linarith [(abs_le.1 (h i)).1])
  exact ⟨by linarith, by linarith⟩

/-- Every in-range rank has a value, with no assumption that samples are distinct. -/
theorem exists_orderStatistic (samples : Index → ℝ) (rank : Nat)
    (hrank : rank < Fintype.card Index) :
    ∃ value, IsOrderStatistic samples rank value := by
  classical
  let values := Finset.univ.image samples
  have hindex : Nonempty Index := Fintype.card_pos_iff.1 (Nat.zero_lt_of_lt hrank)
  let index : Index := Classical.choice hindex
  have hvalues : values.Nonempty := ⟨samples index, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let adequate := values.filter fun v => rank < (Finset.univ.filter fun i => samples i ≤ v).card
  have hall : (Finset.univ.filter fun i => samples i ≤ values.max' hvalues) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Finset.le_max' values _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have had : adequate.Nonempty := ⟨values.max' hvalues, Finset.mem_filter.2
    ⟨Finset.max'_mem _ hvalues, by simpa [hall] using hrank⟩⟩
  let v := adequate.min' had
  have vmem : v ∈ adequate := Finset.min'_mem _ _
  refine ⟨v, ?_, (Finset.mem_filter.1 vmem).2⟩
  by_contra! hbelow
  let below := Finset.univ.filter fun i => samples i < v
  have hb : below.Nonempty := Finset.card_pos.1 (Nat.zero_lt_of_lt hbelow)
  let earlier := below.image samples
  have he : earlier.Nonempty := hb.image _
  let u := earlier.max' he
  have humem : u ∈ earlier := Finset.max'_mem _ _
  obtain ⟨i, hi, hue⟩ := Finset.mem_image.1 humem
  have huv : u < v := hue ▸ (Finset.mem_filter.1 hi).2
  have hsubset : below ⊆ Finset.univ.filter (fun j => samples j ≤ u) := by
    intro j hj
    exact Finset.mem_filter.2 ⟨Finset.mem_univ j,
      Finset.le_max' earlier _ (Finset.mem_image_of_mem _ hj)⟩
  have huad : u ∈ adequate := Finset.mem_filter.2
    ⟨hue ▸ Finset.mem_image_of_mem samples (Finset.mem_univ i),
      hbelow.trans_le (Finset.card_le_card hsubset)⟩
  exact (not_lt_of_ge (Finset.min'_le adequate _ huad)) huv

/-- Averages preserve a uniform error bound, including climatological
smoothing when the window and missing-value mask agree. -/
theorem mean_abs_sub_le [Nonempty Index] (samples reference : Index → ℝ) {tolerance : ℝ}
    (h : ∀ i, |samples i - reference i| ≤ tolerance) :
    |(𝔼 i, samples i) - (𝔼 i, reference i)| ≤ tolerance := by
  rw [← Finset.expect_sub_distrib]
  apply abs_le.2
  constructor
  · rw [← Fintype.expect_const (ι := Index) (-tolerance)]
    exact Finset.expect_le_expect (fun i _ => (abs_le.1 (h i)).1)
  · rw [← Fintype.expect_const (ι := Index) tolerance]
    exact Finset.expect_le_expect (fun i _ => (abs_le.1 (h i)).2)

noncomputable def interpolate (weight lower upper : ℝ) : ℝ :=
  (1 - weight) * lower + weight * upper

theorem interpolate_abs_sub_le {weight lower upper lower' upper' tolerance : ℝ}
    (hw₀ : 0 ≤ weight) (hw₁ : weight ≤ 1)
    (hl : |lower - lower'| ≤ tolerance) (hu : |upper - upper'| ≤ tolerance) :
    |interpolate weight lower upper - interpolate weight lower' upper'| ≤ tolerance := by
  calc
    _ = |(1 - weight) * (lower - lower') + weight * (upper - upper')| := by
      unfold interpolate
      ring_nf
    _ ≤ |(1 - weight) * (lower - lower')| + |weight * (upper - upper')| := abs_add_le _ _
    _ ≤ tolerance := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hw₁), abs_of_nonneg hw₀]
      calc
        _ ≤ (1 - weight) * tolerance + weight * tolerance :=
          add_le_add (mul_le_mul_of_nonneg_left hl (sub_nonneg.2 hw₁)) (mul_le_mul_of_nonneg_left hu hw₀)
        _ = tolerance := by ring

/-- Type 7 uses the zero-based fractional rank `(n - 1) p`. At the
upper endpoint the two ranks coincide. -/
noncomputable def typeSevenRank (size : Nat) (p : ℝ) : ℝ :=
  (↑(size - 1) : ℝ) * p

def IsTypeSevenQuantile (samples : Index → ℝ) (p value : ℝ) : Prop :=
  let last := Fintype.card Index - 1
  let rank := typeSevenRank (Fintype.card Index) p
  let lowerRank := ⌊rank⌋₊
  ∃ lower upper,
    IsOrderStatistic samples lowerRank lower ∧
      IsOrderStatistic samples (min (lowerRank + 1) last) upper ∧
      value = interpolate (rank - lowerRank) lower upper

theorem existsUnique_typeSevenQuantile [Nonempty Index] (samples : Index → ℝ) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : ∃! value, IsTypeSevenQuantile samples p value := by
  let last := Fintype.card Index - 1
  let rank := typeSevenRank (Fintype.card Index) p
  let lowerRank := ⌊rank⌋₊
  have hlast : last < Fintype.card Index := Nat.sub_lt Fintype.card_pos Nat.one_pos
  have hrank : rank ≤ last := by
    simpa [rank, typeSevenRank, last] using mul_le_mul_of_nonneg_left hp₁ (Nat.cast_nonneg last : (0 : ℝ) ≤ last)
  have hpos : 0 ≤ rank := mul_nonneg (Nat.cast_nonneg _) hp₀
  have hlower : lowerRank < Fintype.card Index :=
    (Nat.floor_lt hpos).2 (hrank.trans_lt (by exact_mod_cast hlast))
  obtain ⟨lower, hlo⟩ := exists_orderStatistic samples lowerRank
    hlower
  obtain ⟨upper, hup⟩ := exists_orderStatistic samples (min (lowerRank + 1) last)
    ((min_le_right _ _).trans_lt hlast)
  refine ⟨interpolate (rank - lowerRank) lower upper, ⟨lower, upper, hlo, hup, rfl⟩, ?_⟩
  rintro _ ⟨lower', upper', hlo', hup', rfl⟩
  rw [orderStatistic_unique hlo' hlo, orderStatistic_unique hup' hup]

theorem typeSevenQuantile_abs_sub_le {samples reference : Index → ℝ}
    {p value referenceValue tolerance : ℝ} (hp₀ : 0 ≤ p)
    (hv : IsTypeSevenQuantile samples p value) (hr : IsTypeSevenQuantile reference p referenceValue)
    (h : ∀ i, |samples i - reference i| ≤ tolerance) : |value - referenceValue| ≤ tolerance := by
  obtain ⟨lower, upper, hlo, hup, rfl⟩ := hv
  obtain ⟨lower', upper', hlo', hup', rfl⟩ := hr
  let rank := typeSevenRank (Fintype.card Index) p
  have hpos : 0 ≤ rank := mul_nonneg (Nat.cast_nonneg _) hp₀
  exact interpolate_abs_sub_le (sub_nonneg.2 (Nat.floor_le hpos))
    (by linarith [Nat.lt_floor_add_one rank])
    (orderStatistic_abs_sub_le hlo hlo' h) (orderStatistic_abs_sub_le hup hup' h)

#print axioms orderStatistic_unique
#print axioms orderStatistic_abs_sub_le
#print axioms exists_orderStatistic
#print axioms mean_abs_sub_le
#print axioms interpolate_abs_sub_le
#print axioms existsUnique_typeSevenQuantile
#print axioms typeSevenQuantile_abs_sub_le

end GeoLean.Statistics.EmpiricalQuantile

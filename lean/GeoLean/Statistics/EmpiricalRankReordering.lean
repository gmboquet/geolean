import Mathlib.Data.Fin.Tuple.Sort
import GeoLean.Statistics.EnsembleRankCoupling
import GeoLean.Statistics.WeightedFiniteLaw
import GeoLean.Statistics.RealLawQuantile

/-!
# Finite ordinal rank reordering

The template supplies row order and the donor supplies the values.
Sorting breaks template ties by the original row index. The donor
multiset, and hence the entire marginal empirical law, is preserved.
-/

namespace GeoLean.Statistics.EmpiricalRankReordering

open MeasureTheory
open ProbabilityTheory (cdf)
open RealLawQuantile (quantile)

variable {n : ℕ}

noncomputable section

def ordinalRank (template : Fin n → ℝ) : Equiv.Perm (Fin n) :=
  (Tuple.sort template).symm

def donorPermutation (donor template : Fin n → ℝ) : Equiv.Perm (Fin n) :=
  (ordinalRank template).trans (Tuple.sort donor)

def reorder (donor template : Fin n → ℝ) (i : Fin n) : ℝ :=
  donor (donorPermutation donor template i)

theorem marginal_sum (donor template : Fin n → ℝ) (test : ℝ → ℝ) :
    ∑ i, test (reorder donor template i) = ∑ i, test (donor i) :=
  EnsembleRankCoupling.marginal_preserved donor id (donorPermutation donor template) test

def empiricalLaw (sample : Fin n → ℝ) : Measure ℝ :=
  WeightedFiniteLaw.law (fun _ => (n : ℝ)⁻¹) sample

theorem empiricalLaw_reorder (donor template : Fin n → ℝ) :
    empiricalLaw (reorder donor template) = empiricalLaw donor := by
  unfold empiricalLaw WeightedFiniteLaw.law reorder
  exact Equiv.sum_comp (donorPermutation donor template)
    (fun j => ENNReal.ofReal ((n : ℝ)⁻¹) • Measure.dirac (donor j))

theorem cdf_reorder (donor template : Fin n → ℝ) (x : ℝ) :
    cdf (empiricalLaw (reorder donor template)) x = cdf (empiricalLaw donor) x := by
  rw [empiricalLaw_reorder]

theorem quantile_reorder (donor template : Fin n → ℝ) (p : ℝ) :
    quantile (empiricalLaw (reorder donor template)) p = quantile (empiricalLaw donor) p := by
  rw [empiricalLaw_reorder]

theorem rank_le_of_value_lt (template : Fin n → ℝ) {i j : Fin n} (h : template i < template j) :
    ordinalRank template i ≤ ordinalRank template j := by
  by_contra! hij
  have hh := Tuple.monotone_sort template hij.le
  simp [ordinalRank] at hh
  exact h.not_ge hh

theorem earlier_row_rank_lt_of_tie (template : Fin n → ℝ) {i j : Fin n}
    (h : template i = template j) (hij : i < j) :
    ordinalRank template i < ordinalRank template j := by
  by_contra! hji
  have hne : ordinalRank template j ≠ ordinalRank template i :=
    fun he => hij.ne ((ordinalRank template).injective he).symm
  have hlt := lt_of_le_of_ne hji hne
  have htied (u : Fin n) : Tuple.sort template (ordinalRank template u) = u := by
    simp [ordinalRank]
  have hs := (Tuple.eq_sort_iff.mp (rfl : Tuple.sort template = Tuple.sort template)).2
    _ _ hlt (by rwa [htied, htied, eq_comm])
  rw [htied, htied] at hs
  exact hij.not_gt hs

theorem reorder_le_of_rank_le (donor template : Fin n → ℝ) {i j : Fin n}
    (h : ordinalRank template i ≤ ordinalRank template j) :
    reorder donor template i ≤ reorder donor template j :=
  Tuple.monotone_sort donor h

theorem reorder_strict_rank_iff (donor template : Fin n → ℝ) (h : Function.Injective donor)
    (i j : Fin n) :
    reorder donor template i < reorder donor template j ↔ ordinalRank template i < ordinalRank template j := by
  have hs : StrictMono (donor ∘ Tuple.sort donor) :=
    (Tuple.monotone_sort donor).strictMono_of_injective (h.comp (Tuple.sort donor).injective)
  exact hs.lt_iff_lt

theorem ordinalRank_reorder_of_injective (donor template : Fin n → ℝ)
    (hinj : Function.Injective donor) :
    ordinalRank (reorder donor template) = ordinalRank template := by
  suffices he : Tuple.sort template = Tuple.sort (reorder donor template) by
    exact congrArg Equiv.symm he.symm
  have hs (i : Fin n) : reorder donor template (Tuple.sort template i) = donor (Tuple.sort donor i) := by
    simp [reorder, donorPermutation, ordinalRank]
  apply Tuple.eq_sort_iff.mpr
  refine ⟨?_, ?_⟩
  · intro i j hij
    simpa [Function.comp_def, hs] using Tuple.monotone_sort donor hij
  · intro i j hij he
    rw [hs, hs] at he
    exact (hij.ne ((Tuple.sort donor).injective (hinj he))).elim

end

end GeoLean.Statistics.EmpiricalRankReordering

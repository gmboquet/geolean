import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Quantile reordering for ensemble copula coupling

A permutation at each site preserves its ensemble of calibrated marginal
quantiles. If the levels and the quantile function are strictly increasing,
the permutation also determines the ordering across ensemble members.
-/

namespace GeoLean.Statistics.EnsembleRankCoupling

open scoped BigOperators

noncomputable section

def plottingLevel {n : ℕ} (index : Fin n) : ℝ :=
  ((index.val : ℝ) + 1) / ((n : ℝ) + 1)

theorem plottingLevel_interior {n : ℕ} (index : Fin n) :
    0 < plottingLevel index ∧ plottingLevel index < 1 := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hi : (index.val : ℝ) < n := by exact_mod_cast index.isLt
  unfold plottingLevel
  refine ⟨div_pos (by positivity) hn, (div_lt_one hn).2 ?_⟩
  linarith

theorem plottingLevel_strictMono (n : ℕ) : StrictMono (plottingLevel : Fin n → ℝ) := by
  intro i j hij
  have hcast : (i.val : ℝ) < j.val := by exact_mod_cast hij
  exact div_lt_div_of_pos_right (add_lt_add_right hcast 1) (by positivity)

def reordered {n : ℕ} (levels : Fin n → ℝ) (quantile : ℝ → ℝ) (ranks : Equiv.Perm (Fin n))
    (member : Fin n) : ℝ :=
  quantile (levels (ranks member))

/-- Equality of the calibrated marginal empirical measures, expressed by
all real test-function sums. -/
theorem marginal_preserved {n : ℕ} (levels : Fin n → ℝ) (quantile : ℝ → ℝ)
    (ranks : Equiv.Perm (Fin n)) (test : ℝ → ℝ) :
    (∑ member, test (reordered levels quantile ranks member)) =
      ∑ j, test (quantile (levels j)) := by
  exact Equiv.sum_comp ranks (fun j => test (quantile (levels j)))

theorem strict_rank_preserved {n : ℕ} (levels : Fin n → ℝ) (quantile : ℝ → ℝ)
    (hq : StrictMono (quantile ∘ levels)) (ranks : Equiv.Perm (Fin n))
    (i j : Fin n) :
    reordered levels quantile ranks i < reordered levels quantile ranks j ↔ ranks i < ranks j :=
  hq.lt_iff_lt

theorem source_rank_order_preserved {n : ℕ} (levels : Fin n → ℝ) (quantile : ℝ → ℝ)
    (hq : StrictMono (quantile ∘ levels)) (ranks : Equiv.Perm (Fin n))
    (raw : Fin n → ℝ) (hraw : ∀ i j, raw i < raw j ↔ ranks i < ranks j) :
    ∀ i j, reordered levels quantile ranks i < reordered levels quantile ranks j ↔ raw i < raw j :=
  fun i j => (strict_rank_preserved levels quantile hq ranks i j).trans (hraw i j).symm

end

end GeoLean.Statistics.EnsembleRankCoupling

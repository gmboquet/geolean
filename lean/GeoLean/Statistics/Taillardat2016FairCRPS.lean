import GeoLean.Statistics.OrderedEnsembleMoments

/-!
# Taillardat et al. (2016), fair ensemble CRPS and skill

Equation (7) is the finite fair-ensemble estimator.  On a sorted sample,
the ordered-pair identity rewrites its correction with rank weights.
Equation (8) compares two systems by one minus their score ratio.
-/

namespace GeoLean.Statistics.Taillardat2016FairCRPS

open scoped BigOperators

noncomputable section

/-- The fair ensemble estimator printed in Eq. (7), including both ordered
pairs `(i,j)` and `(j,i)` in the double sum. -/
def fairScore {n : ℕ} (x : Fin n → ℝ) (y : ℝ) : ℝ :=
  (∑ i, |x i - y|) / (n : ℝ) -
    (∑ i, ∑ j, |x i - x j|) / (2 * (n : ℝ) * ((n : ℝ) - 1))

/-- The CRPS skill score printed in Eq. (8). -/
def skillScore (scoreA scoreB : ℝ) : ℝ := 1 - scoreA / scoreB

/-- Rank-weighted form of the fair estimator for at least two members. -/
theorem fairScore_eq_rankWeighted {n : ℕ} (x : Fin n → ℝ) (y : ℝ)
    (hx : Monotone x) (hn : 1 < n) :
    fairScore x y = (∑ i, |x i - y|) / (n : ℝ) -
      (∑ i : Fin n, (2 * (i.val : ℝ) + 1 - n) * x i) /
        ((n : ℝ) * ((n : ℝ) - 1)) := by
  rw [fairScore, OrderedEnsembleMoments.sorted_absolute_pair_sum x hx]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have hn' : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  field_simp [hn0, hn1]

/-- Algebraic form of Eq. (8) away from a zero reference score. -/
theorem skillScore_eq_sub_div {scoreA scoreB : ℝ} (hB : scoreB ≠ 0) :
    skillScore scoreA scoreB = (scoreB - scoreA) / scoreB := by
  unfold skillScore
  field_simp [hB]

/-- With a positive reference CRPS, positive skill is exactly a lower score. -/
theorem skillScore_pos_iff {scoreA scoreB : ℝ} (hB : 0 < scoreB) :
    0 < skillScore scoreA scoreB ↔ scoreA < scoreB := by
  rw [skillScore, show (0 : ℝ) < 1 - scoreA / scoreB ↔ scoreA / scoreB < 1 by
    constructor <;> intro h <;> linarith]
  exact div_lt_one hB

end

end GeoLean.Statistics.Taillardat2016FairCRPS

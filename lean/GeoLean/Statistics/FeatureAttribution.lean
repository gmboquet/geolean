import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! # Shapley efficiency along individual feature orders and averaged orders -/

namespace GeoLean.Statistics.XiaoLearningChecks

/-- Two-feature specialization of the SHAP efficiency property. v₀ is
the baseline, v₁ and v₂ the single-feature values and v₁₂ the full value. -/
theorem two_feature_shapley_efficiency (v₀ v₁ v₂ v₁₂ : ℝ) :
    let first := ((v₁ - v₀) + (v₁₂ - v₂)) / 2
    let second := ((v₂ - v₀) + (v₁₂ - v₁)) / 2
    first + second = v₁₂ - v₀ := by
  dsimp only
  ring

end GeoLean.Statistics.XiaoLearningChecks

namespace GeoLean.Statistics.XiaoLearningDerivations

/-- A marginal contribution in a feature order, as used by the permutation
form of the SHAP allocation. The coalition is the set of prior features. -/
noncomputable def marginalSum {Feature : Type*} [DecidableEq Feature] (v : Finset Feature → ℝ) :
    Finset Feature → List Feature → ℝ
  | _, [] => 0
  | known, f :: rest =>
    (v (insert f known) - v known) + marginalSum v (insert f known) rest

/-- Petroleum Science Eqs. (1)–(2). Along every complete order, the sum of
the feature contributions equals the prediction increment. -/
theorem shap_marginals_telescope {Feature : Type*} [DecidableEq Feature]
    (v : Finset Feature → ℝ) (order : List Feature) (known : Finset Feature) :
    marginalSum v known order = v (known ∪ order.toFinset) - v known := by
  induction order generalizing known with
  | nil => simp [marginalSum]
  | cons f rest ih =>
    simp only [marginalSum, ih, List.toFinset_cons]
    have h : insert f known ∪ rest.toFinset = known ∪ insert f rest.toFinset := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    rw [h]
    ring

/-- Average marginal totals over a nonempty finite collection of complete
orders. Uniform averaging over all permutations is the permutation
form of Shapley efficiency. -/
theorem shap_complete_order_average {Feature Order : Type*} [DecidableEq Feature]
    [Fintype Order] [Nonempty Order] (v : Finset Feature → ℝ)
    (features : Finset Feature) (ordering : Order → List Feature)
    (complete : ∀ i, (ordering i).toFinset = features) :
    (∑ i, marginalSum v ∅ (ordering i)) / (Fintype.card Order : ℝ) =
      v features - v ∅ := by
  have count : (Fintype.card Order : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  simp [shap_marginals_telescope, complete, nsmul_eq_mul]
  field_simp [count]

#print axioms shap_marginals_telescope
#print axioms shap_complete_order_average

end GeoLean.Statistics.XiaoLearningDerivations

namespace GeoLean.Statistics.FeatureAttribution

/-- Independent perturbations of the response and reference. A positive
predicted improvement guarantees actual gain only above their joint
uncertainty. The candidate policy must also be feasible. -/
theorem gain_enclosure {design baseline truth control r s : ℚ}
    (candidate : |design - truth| ≤ r) (reference : |baseline - control| ≤ s) :
    design - baseline - (r+s) ≤ truth - control ∧
    truth - control ≤ design - baseline + (r+s) := by
  rcases abs_le.mp candidate with ⟨_, _⟩
  rcases abs_le.mp reference with ⟨_, _⟩
  constructor <;> linarith

/-- Pointwise optimality across all wells implies aggregate improvement
over a feasible baseline for each well. Aggregate improvement alone does
not certify those per-well inequalities. -/
theorem aggregate_gain {I : Type*} [Fintype I] {D : Type*}
    (feasible : I → D → Prop) (value : I → D → ℝ)
    (chosen baseline : I → D) (allowed : ∀ i, feasible i (baseline i))
    (best : ∀ i d, feasible i d → value i d ≤ value i (chosen i)) :
    ∑ i, value i (baseline i) ≤ ∑ i, value i (chosen i) :=
  Finset.sum_le_sum fun i _ => best i _ (allowed i)

end GeoLean.Statistics.FeatureAttribution

namespace GeoLean.Statistics.FeatureAttribution

alias two_feature_shapley_efficiency :=
  GeoLean.Statistics.XiaoLearningChecks.two_feature_shapley_efficiency

export GeoLean.Statistics.XiaoLearningDerivations
  (marginalSum)
alias shap_marginals_telescope :=
  GeoLean.Statistics.XiaoLearningDerivations.shap_marginals_telescope
alias shap_complete_order_average :=
  GeoLean.Statistics.XiaoLearningDerivations.shap_complete_order_average

end GeoLean.Statistics.FeatureAttribution

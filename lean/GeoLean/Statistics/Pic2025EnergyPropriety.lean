import GeoLean.Statistics.StrictEnergyScore

/-!
# The energy score and patched energy score in Pic et al. (2025)

Equation (12) is strictly proper on the stated finite-moment family.
The weighted patches in Eq. (14) identify precisely the positively weighted
patch marginals. A patch is represented with zeros at its excluded sites.
-/

namespace GeoLean.Statistics.Pic2025EnergyPropriety

open MeasureTheory ProperScoreComposition Set
open scoped BigOperators

noncomputable section

variable {Site Patch : Type*} [Fintype Site]

theorem equation_12_strictly_proper (α : ℝ) (hα : α ∈ Ioo 0 2) :
    StrictlyProperOn (EnergyScore.score (EnergyScore.normPower α))
      (StrictEnergyScore.lawFamily (Site := Site) α) :=
  StrictEnergyScore.strictly_proper α hα

def restrictToPatch (patch : Finset Site) (x : EuclideanSpace ℝ Site) : EuclideanSpace ℝ Site := by
  classical
  exact WithLp.toLp 2 fun i => if i ∈ patch then x i else 0

theorem patch_squared_distance (patch : Finset Site) (x y : EuclideanSpace ℝ Site) :
    ‖restrictToPatch patch x - restrictToPatch patch y‖ ^ 2 =
      ∑ i ∈ patch, ‖x i - y i‖ ^ 2 := by
  classical
  rw [PiLp.norm_sq_eq_of_L2]
  conv_rhs => rw [← Finset.filter_univ_mem patch, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  change ‖(if i ∈ patch then x i else 0) - (if i ∈ patch then y i else 0)‖ ^ 2 =
    if i ∈ patch then ‖x i - y i‖ ^ 2 else 0
  by_cases h : i ∈ patch <;> simp [h]

omit [Fintype Site] in
private theorem patch_continuous (patch : Finset Site) : Continuous (restrictToPatch patch) := by
  classical
  unfold restrictToPatch
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  by_cases h : i ∈ patch
  · simpa only [if_pos h] using PiLp.continuous_apply 2 (fun _ : Site => ℝ) i
  · simpa only [if_neg h] using (continuous_const : Continuous (fun _ : EuclideanSpace ℝ Site => (0 : ℝ)))

theorem patch_preserves_moment (patch : Finset Site) (α : ℝ) (hα : 0 ≤ α)
    {F : Measure (EuclideanSpace ℝ Site)} (hF : F ∈ StrictEnergyScore.lawFamily α) :
    F.map (restrictToPatch patch) ∈ StrictEnergyScore.lawFamily α := by
  classical
  have hc := patch_continuous patch
  have hm : Measurable (fun x : EuclideanSpace ℝ Site => ‖x‖ ^ α) :=
    (continuous_norm.rpow_const fun _ => Or.inr hα).measurable
  letI := hF.1
  refine ⟨Measure.isProbabilityMeasure_map hc.measurable.aemeasurable, ?_⟩
  apply (integrable_map_measure hm.aestronglyMeasurable hc.measurable.aemeasurable).2
  apply hF.2.mono'
  · exact (by fun_prop : Measurable (fun x => ‖restrictToPatch patch x‖ ^ α)).aestronglyMeasurable
  · filter_upwards with x
    simp only [Function.comp_apply]
    have h0 : restrictToPatch patch (0 : EuclideanSpace ℝ Site) = 0 := by
      ext i
      change (if i ∈ patch then (0 : ℝ) else 0) = _
      simp
    have hsq := patch_squared_distance patch x 0
    rw [h0, sub_zero] at hsq
    simp only [PiLp.zero_apply, sub_zero] at hsq
    have hn : ‖restrictToPatch patch x‖ ≤ ‖x‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [hsq, PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg _)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) hn hα

variable [Fintype Patch]

def patchedEnergyScore (patch : Patch → Finset Site) (weight : Patch → ℝ) :
    Score (EuclideanSpace ℝ Site) :=
  aggregate (fun j => transformed (restrictToPatch (patch j))
    (EnergyScore.score (EnergyScore.normPower 1))) weight

private theorem patch_proper (patch : Finset Site) :
    ProperOn (transformed (restrictToPatch patch) (EnergyScore.score (EnergyScore.normPower 1)))
      (StrictEnergyScore.lawFamily (Site := Site) 1) := by
  have h := (equation_12_strictly_proper (Site := Site) 1 ⟨zero_lt_one, by norm_num⟩).toProperOn
  refine proper_transformed _ (patch_continuous patch).measurable _ _ ⟨?_, ?_⟩
  · rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩
    exact h.integrable _ (patch_preserves_moment patch 1 zero_le_one hP)
      _ (patch_preserves_moment patch 1 zero_le_one hQ)
  · rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩
    exact h.optimal _ (patch_preserves_moment patch 1 zero_le_one hP)
      _ (patch_preserves_moment patch 1 zero_le_one hQ)

theorem equation_14_proper (patch : Patch → Finset Site) (weight : Patch → ℝ)
    (hw : ∀ j, 0 ≤ weight j) :
    ProperOn (patchedEnergyScore patch weight) (StrictEnergyScore.lawFamily 1) :=
  proper_aggregate _ _ _ (fun j => patch_proper (patch j)) hw

theorem equation_14_tie_iff (patch : Patch → Finset Site) (weight : Patch → ℝ)
    (hw : ∀ j, 0 ≤ weight j) {F G : Measure (EuclideanSpace ℝ Site)}
    (hF : F ∈ StrictEnergyScore.lawFamily 1) (hG : G ∈ StrictEnergyScore.lawFamily 1) :
    (∫ y, patchedEnergyScore patch weight F y ∂G) =
      (∫ y, patchedEnergyScore patch weight G y ∂G) ↔
    ∀ j, 0 < weight j → F.map (restrictToPatch (patch j)) = G.map (restrictToPatch (patch j)) := by
  unfold patchedEnergyScore
  rw [aggregate_tie_iff _ _ _ (fun j => patch_proper (patch j)) hw F G hF hG]
  have h := equation_12_strictly_proper (Site := Site) 1 ⟨zero_lt_one, by norm_num⟩
  have he (j : Patch) :
      ((∫ y, transformed (restrictToPatch (patch j)) (EnergyScore.score (EnergyScore.normPower 1)) F y ∂G) =
        (∫ y, transformed (restrictToPatch (patch j)) (EnergyScore.score (EnergyScore.normPower 1)) G y ∂G)) ↔
      F.map (restrictToPatch (patch j)) = G.map (restrictToPatch (patch j)) := by
    let T := restrictToPatch (patch j)
    have hFm := patch_preserves_moment (patch j) 1 zero_le_one hF
    have hGm := patch_preserves_moment (patch j) 1 zero_le_one hG
    have hm : Measurable T := (patch_continuous (patch j)).measurable
    rw [expected_transformed T hm _ F G (h.integrable _ hFm _ hGm),
      expected_transformed T hm _ G G (h.integrable _ hGm _ hGm)]
    exact ⟨h.identifies _ hFm _ hGm, fun eq => by rw [eq]⟩
  simp_rw [he]

theorem equation_14_strict_iff (patch : Patch → Finset Site) (weight : Patch → ℝ)
    (hw : ∀ j, 0 ≤ weight j) :
    StrictlyProperOn (patchedEnergyScore patch weight) (StrictEnergyScore.lawFamily 1) ↔
      ∀ F ∈ StrictEnergyScore.lawFamily 1, ∀ G ∈ StrictEnergyScore.lawFamily 1,
        (∀ j, 0 < weight j → F.map (restrictToPatch (patch j)) = G.map (restrictToPatch (patch j))) →
          F = G := by
  constructor
  · intro hs F hF G hG hm
    exact hs.identifies F hF G hG ((equation_14_tie_iff patch weight hw hF hG).2 hm)
  · intro hm
    exact ⟨equation_14_proper patch weight hw, fun F hF G hG he =>
      hm F hF G hG ((equation_14_tie_iff patch weight hw hF hG).1 he)⟩

end

end GeoLean.Statistics.Pic2025EnergyPropriety

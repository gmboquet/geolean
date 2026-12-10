import GeoLean.Statistics.FiniteEnsembleRisk
import GeoLean.Statistics.EnsembleRankCoupling
import GeoLean.Statistics.ScheuererHamill2015Variogram

/-!
# Ensemble sampling and rank coupling in Scheuerer and Hamill (2015)

Equations (4) and (8), and the error-augmented ensemble in Section 5.
The variance penalty concerns repeated independent draws from a fixed
forecast law at a fixed observation. Rank coupling describes the
separate postprocessed wind ensemble and does not imply independence.
-/

namespace GeoLean.Statistics.ScheuererHamillEnsemble

open MeasureTheory ProbabilityTheory
open ProperScoreComposition VariogramScore FiniteEnsembleRisk
open scoped BigOperators

noncomputable section

variable {Site Member Ω : Type*} [Fintype Site] [Fintype Member] [MeasurableSpace Ω]

theorem expected_empirical_score [Nonempty Member] {P : Measure Ω} [IsProbabilityMeasure P]
    (order : ℝ) (hp : 0 < order) (weight : Site × Site → ℝ) (F : Measure (Site → ℝ))
    (hF : F ∈ lawFamily order) (draw : Member → Ω → Site → ℝ) (y : Site → ℝ)
    (hmap : ∀ m, P.map (draw m) = F) (hm : ∀ m, Measurable (draw m))
    (hi : Pairwise fun m n => IndepFun (draw m) (draw n) P) :
    (∫ ω, score order weight (SquaredFeatureScore.ensemble (fun m => draw m ω)) y ∂P) =
      score order weight F y +
        (∑ pair, weight pair * variance (differencePower order pair) F) / (Fintype.card Member : ℝ) := by
  let μhat := fun pair => sampleMean (fun m => differencePower order pair ∘ draw m)
  have hL2 (pair : Site × Site) (m : Member) :
      MemLp (differencePower order pair ∘ draw m) 2 P := by
    apply (memLp_map_measure_iff (measurable_differencePower order pair).aestronglyMeasurable
      (hm m).aemeasurable).1
    rw [hmap m]
    exact pair_memLp order hp hF pair
  have hterm (pair : Site × Site) :
      (∫ ω, (differencePower order pair y - μhat pair ω)^2 ∂P) =
        (differencePower order pair y - ∫ x, differencePower order pair x ∂F)^2 +
          variance (differencePower order pair) F / (Fintype.card Member : ℝ) :=
    squared_risk_of_forecast_law F _ (measurable_differencePower order pair)
      (pair_memLp order hp hF pair) draw hmap hm hi _
  simp only [score, SquaredFeatureScore.score, aggregate, SquaredFeatureScore.squared,
    ensemble_pair_mean]
  change (∫ ω, ∑ pair, weight pair * (differencePower order pair y - μhat pair ω)^2 ∂P) = _
  rw [integral_finset_sum]
  · simp_rw [integral_const_mul, hterm, mul_add, ← mul_div_assoc, Finset.sum_add_distrib,
      Finset.sum_div]
  · intro pair _
    exact ((memLp_const (differencePower order pair y)).sub
      (sampleMean_memLp (hL2 pair))).integrable_sq.const_mul (weight pair)

/-- A higher population feature risk can give a lower expected empirical
score at size 20 when its forecast feature has lower variance. -/
theorem finite_ensemble_penalty_can_change_order :
    (1 - 1 : ℝ)^2 < (1 - 11 / 10 : ℝ)^2 ∧
      (1 - 11 / 10 : ℝ)^2 + 0 / 20 < (1 - 1 : ℝ)^2 + 1 / 20 := by
  norm_num

/-- The double sum in Section 5 is the ordinary finite-ensemble score
on the product of member and observation-error indices. -/
theorem section_5_observation_error_score {Error : Type*} [Fintype Error]
    (order : ℝ) (weight : Site × Site → ℝ) (forecast : Member → Site → ℝ)
    (noise : Error → Site → ℝ) (y : Site → ℝ) :
    score order weight (SquaredFeatureScore.ensemble
      (fun (idx : Member × Error) site => forecast idx.1 site + noise idx.2 site)) y =
      ∑ pair, weight pair *
        (differencePower order pair y -
          (∑ m, ∑ e, |forecast m pair.1 + noise e pair.1 -
            (forecast m pair.2 + noise e pair.2)| ^ order) /
            ((Fintype.card Member : ℝ) * Fintype.card Error)) ^ 2 := by
  simp only [score, SquaredFeatureScore.score, aggregate, SquaredFeatureScore.squared]
  simp_rw [ensemble_pair_mean]
  simp only [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, differencePower]

/-- Equation (8) uses the interior levels 1/12 through 11/12. Its calibrated
marginal is unchanged by reordering, and raw rank order is preserved when
the quantile function is strict on that range and the supplied ranks agree. -/
theorem equation_8 (q : ℝ → ℝ) (hq : StrictMonoOn q (Set.Ioo 0 1)) (rank : Equiv.Perm (Fin 11))
    (raw : Fin 11 → ℝ) (hraw : ∀ i j, raw i < raw j ↔ rank i < rank j) :
    (∀ i, 0 < EnsembleRankCoupling.plottingLevel (rank i) ∧
      EnsembleRankCoupling.plottingLevel (rank i) < 1) ∧
    (∀ test : ℝ → ℝ,
      (∑ i, test (q (EnsembleRankCoupling.plottingLevel (rank i)))) =
        ∑ j : Fin 11, test (q (EnsembleRankCoupling.plottingLevel j))) ∧
    (∀ i j, q (EnsembleRankCoupling.plottingLevel (rank i)) <
        q (EnsembleRankCoupling.plottingLevel (rank j)) ↔ raw i < raw j) := by
  have hqlevels : StrictMono (q ∘ (EnsembleRankCoupling.plottingLevel : Fin 11 → ℝ)) := by
    intro i j hij
    exact hq (EnsembleRankCoupling.plottingLevel_interior i)
      (EnsembleRankCoupling.plottingLevel_interior j) (EnsembleRankCoupling.plottingLevel_strictMono 11 hij)
  exact ⟨fun i => EnsembleRankCoupling.plottingLevel_interior (rank i),
    EnsembleRankCoupling.marginal_preserved EnsembleRankCoupling.plottingLevel q rank,
    EnsembleRankCoupling.source_rank_order_preserved EnsembleRankCoupling.plottingLevel q
      hqlevels rank raw hraw⟩

end

end GeoLean.Statistics.ScheuererHamillEnsemble

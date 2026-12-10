import GeoLean.Statistics.KernelFeatureScore
import GeoLean.Statistics.SquaredFeatureScore
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Energy scores and finite-ensemble sampling

The cross expectation uses the product of the forecast and verifying laws.
A score computed on the empirical law uses the full member-pair count.
Independent draws allow an unbiased within-forecast term from distinct
member pairs.
-/

namespace GeoLean.Statistics.EnergyScore

open MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace

noncomputable section

variable {X Ω Member : Type*} [MeasurableSpace X] [MeasurableSpace Ω]

def pairExpectation (D : X × X → ℝ) (F G : Measure X) : ℝ :=
  ∫ pair, D pair ∂F.prod G

def score (D : X × X → ℝ) (F : Measure X) (y : X) : ℝ :=
  (∫ x, D (x, y) ∂F) - pairExpectation D F F / 2

theorem expected_score (D : X × X → ℝ) (F G : Measure X) [IsFiniteMeasure F]
    [IsProbabilityMeasure G] (h : Integrable D (F.prod G)) :
    (∫ y, score D F y ∂G) = pairExpectation D F G - pairExpectation D F F / 2 := by
  unfold score pairExpectation
  rw [integral_sub h.integral_prod_right (integrable_const _), integral_prod_symm D h,
    integral_const, measureReal_univ_eq_one, one_smul]

/-- Twice the expected score gap is the energy distance expression.
The nonnegativity and equality conditions depend on the chosen distance. -/
theorem twice_expected_gap (D : X × X → ℝ) (F G : Measure X)
    [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hFG : Integrable D (F.prod G)) (hGG : Integrable D (G.prod G)) :
    2 * ((∫ y, score D F y ∂G) - ∫ y, score D G y ∂G) =
      2 * pairExpectation D F G - pairExpectation D F F - pairExpectation D G G := by
  rw [expected_score D F G hFG, expected_score D G G hGG]
  ring

def normPower {E : Type*} [NormedAddCommGroup E] (p : ℝ) (xy : E × E) : ℝ :=
  ‖xy.1 - xy.2‖ ^ p

private theorem normPower_le {E : Type*} [NormedAddCommGroup E]
    (p : ℝ) (hp : 0 ≤ p) (xy : E × E) :
    normPower p xy ≤ 2 ^ p * (‖xy.1‖ ^ p + ‖xy.2‖ ^ p) := by
  calc
    normPower p xy ≤ (2 * max ‖xy.1‖ ‖xy.2‖) ^ p := by
      apply Real.rpow_le_rpow (norm_nonneg _) _ hp
      have h := norm_sub_le xy.1 xy.2
      linarith [le_max_left ‖xy.1‖ ‖xy.2‖, le_max_right ‖xy.1‖ ‖xy.2‖]
    _ ≤ 2 ^ p * (‖xy.1‖ ^ p + ‖xy.2‖ ^ p) := by
      rw [Real.mul_rpow (by norm_num) (le_trans (norm_nonneg _) (le_max_left _ _))]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
      rw [max_def]
      split <;> linarith [Real.rpow_nonneg (norm_nonneg xy.1) p, Real.rpow_nonneg (norm_nonneg xy.2) p]

theorem normPower_integrable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (p : ℝ) (hp : 0 < p)
    {F G : Measure E} [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hF : Integrable (fun x : E => ‖x‖ ^ p) F)
    (hG : Integrable (fun x : E => ‖x‖ ^ p) G) :
    Integrable (normPower p) (F.prod G) := by
  have hdom : Integrable (fun xy : E × E => 2 ^ p * (‖xy.1‖ ^ p + ‖xy.2‖ ^ p))
      (F.prod G) := ((hF.comp_fst G).add (hG.comp_snd F)).const_mul _
  apply hdom.mono'
  · exact (by fun_prop : Measurable (fun xy : E × E => ‖xy.1 - xy.2‖ ^ p)).aestronglyMeasurable
  · filter_upwards with xy
    rw [Real.norm_of_nonneg (show 0 ≤ normPower p xy from Real.rpow_nonneg (norm_nonneg _) _)]
    exact normPower_le p hp.le xy

theorem normPower_observation_integrable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (p : ℝ) (hp : 0 < p)
    {F : Measure E} [IsFiniteMeasure F] (hF : Integrable (fun x : E => ‖x‖ ^ p) F) (y : E) :
    Integrable (fun x => normPower p (x, y)) F := by
  have hdom : Integrable (fun x : E => 2 ^ p * (‖x‖ ^ p + ‖y‖ ^ p)) F :=
    (hF.add (integrable_const _)).const_mul _
  apply hdom.mono'
  · exact (by fun_prop : Measurable (fun x : E => ‖x - y‖ ^ p)).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_of_nonneg (show 0 ≤ normPower p (x, y) from Real.rpow_nonneg (norm_nonneg _) _)]
    exact normPower_le p hp.le (x, y)

theorem squared_norm_score {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (F : Measure E) [IsProbabilityMeasure F] (hF : MemLp (fun x : E => x) 2 F) (y : E) :
    score (normPower 2) F y = ‖(∫ x, x ∂F) - y‖ ^ 2 := by
  have hId := hF.integrable (by norm_num)
  have hnorm : Integrable (fun x : E => ‖x‖ ^ 2) F := hF.integrable_norm_pow' (p := 2)
  have hProd : Integrable (normPower 2) (F.prod F) :=
    normPower_integrable 2 (by norm_num) (by simpa [Real.rpow_two] using hnorm)
      (by simpa [Real.rpow_two] using hnorm)
  have hpair (z : E) : (∫ x, ‖x - z‖ ^ 2 ∂F) =
      (∫ x, ‖x‖ ^ 2 ∂F) - 2 * (∫ x, ⟪x, z⟫_ℝ ∂F) + ‖z‖ ^ 2 := by
    have hi : Integrable (fun x => ⟪x, z⟫_ℝ) F := by
      have h : Integrable (fun x => ⟪z, x⟫_ℝ) F := (innerSL ℝ z).integrable_comp hId
      simpa only [real_inner_comm z] using h
    have hc : Integrable (fun x => 2 * ⟪x, z⟫_ℝ) F := hi.const_mul 2
    have hs : Integrable (fun x => ‖x‖ ^ 2 - 2 * ⟪x, z⟫_ℝ) F := hnorm.sub hc
    simp_rw [norm_sub_sq_real]
    rw [integral_add hs (integrable_const (‖z‖ ^ 2)), integral_sub hnorm hc,
      integral_const_mul, integral_const,
      measureReal_univ_eq_one, one_smul]
  have hInner : Integrable (fun z => ∫ x, ⟪x, z⟫_ℝ ∂F) F := by
    have h (z : E) : (∫ x, ⟪x, z⟫_ℝ ∂F) = ⟪∫ x, x ∂F, z⟫_ℝ := by
      simp only [real_inner_comm z]
      exact (innerSL ℝ z).integral_comp_comm hId
    simp_rw [h]
    exact (innerSL ℝ (∫ x, x ∂F)).integrable_comp hId
  have hKernel := KernelFeatureScore.kernel_expectations (fun x : E => x) F y hId
  simp only [KernelFeatureScore.meanScore, KernelFeatureScore.featureKernel,
    real_inner_self_eq_norm_sq] at hKernel
  unfold score pairExpectation
  rw [integral_prod_symm _ hProd]
  simp_rw [normPower, Real.rpow_two, hpair]
  have hc : Integrable (fun z => 2 * ∫ x, ⟪x, z⟫_ℝ ∂F) F := hInner.const_mul 2
  have hs : Integrable (fun z => (∫ x : E, ‖x‖ ^ 2 ∂F) - 2 * ∫ x, ⟪x, z⟫_ℝ ∂F) F :=
    (integrable_const _).sub hc
  rw [integral_add hs hnorm, integral_sub (integrable_const (∫ x : E, ‖x‖ ^ 2 ∂F)) hc,
    integral_const_mul, integral_const,
    measureReal_univ_eq_one, one_smul]
  have hsym : (∫ z, ∫ x, ⟪x, z⟫_ℝ ∂F ∂F) = ∫ x, ∫ z, ⟪x, z⟫_ℝ ∂F ∂F := by
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => integral_congr_ae
      (Filter.Eventually.of_forall fun _ => real_inner_comm _ _))
  rw [hsym]
  linarith

variable [Fintype Member]

def observationSum (D : X × X → ℝ) (x : Member → X) (y : X) : ℝ :=
  ∑ i, D (x i, y)

def distinctPairSum [DecidableEq Member] (D : X × X → ℝ) (x : Member → X) : ℝ :=
  ∑ ij ∈ (Finset.univ : Finset Member).offDiag, D (x ij.1, x ij.2)

def empiricalScore [DecidableEq Member] (D : X × X → ℝ) (x : Member → X) (y : X) : ℝ :=
  observationSum D x y / Fintype.card Member -
    distinctPairSum D x / (2 * (Fintype.card Member : ℝ) ^ 2)

def unbiasedScore [DecidableEq Member] (D : X × X → ℝ) (x : Member → X) (y : X) : ℝ :=
  observationSum D x y / Fintype.card Member -
    distinctPairSum D x / (2 * (Fintype.card Member : ℝ) * (Fintype.card Member - 1))

omit [MeasurableSpace X] in
theorem empirical_pair_sum [DecidableEq Member] {D : X × X → ℝ} (hD : ∀ x, D (x, x) = 0)
    (x : Member → X) :
    distinctPairSum D x = ∑ i, ∑ j, D (x i, x j) := by
  unfold distinctPairSum
  rw [← Fintype.sum_prod_type (fun ij : Member × Member => D (x ij.1, x ij.2)),
    ← Finset.univ_product_univ, ← Finset.diag_union_offDiag,
    Finset.sum_union (Finset.disjoint_diag_offDiag _)]
  have hz : (∑ ij ∈ (Finset.univ : Finset Member).diag, D (x ij.1, x ij.2)) = 0 := by
    apply Finset.sum_eq_zero
    intro ij hij
    rw [(Finset.mem_diag.mp hij).2, hD]
  rw [hz, zero_add]

theorem empirical_score_eq [DecidableEq Member] [MeasurableSingletonClass X]
    {D : X × X → ℝ} (hD : ∀ x, D (x, x) = 0) (x : Member → X) (y : X) :
    score D (SquaredFeatureScore.ensemble x) y = empiricalScore D x y := by
  rw [score, SquaredFeatureScore.integral_ensemble, empiricalScore, observationSum,
    pairExpectation, SquaredFeatureScore.ensemble, Measure.prod_smul_left, Measure.prod_smul_right]
  simp only [← Measure.sum_fintype]
  rw [Measure.prod_sum]
  simp only [Measure.dirac_prod_dirac, Measure.sum_fintype, integral_smul_measure]
  rw [integral_finset_sum_measure (fun _ _ => integrable_dirac (by simp))]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  rw [empirical_pair_sum hD, Fintype.sum_prod_type]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem expected_observation_sum {P : Measure Ω} (D : X × X → ℝ)
    (F : Measure X) (y : X) (draw : Member → Ω → X)
    (hm : ∀ i, Measurable (draw i)) (hlaw : ∀ i, P.map (draw i) = F)
    (hD : Measurable D) (hint : Integrable (fun x => D (x, y)) F) :
    (∫ ω, observationSum D (fun i => draw i ω) y ∂P) =
      (Fintype.card Member : ℝ) * ∫ x, D (x, y) ∂F := by
  have hfun : Measurable (fun x => D (x, y)) := hD.comp (measurable_id.prodMk measurable_const)
  unfold observationSum
  rw [integral_finset_sum]
  · simp_rw [← integral_map_of_stronglyMeasurable (hm _) hfun.stronglyMeasurable, hlaw]
    simp
  · intro i _
    apply (integrable_map_measure hfun.aestronglyMeasurable (hm i).aemeasurable).1
    rwa [hlaw]

private theorem expected_distinct_sum [DecidableEq Member] {P : Measure Ω} [IsProbabilityMeasure P]
    (D : X × X → ℝ) (F : Measure X) (draw : Member → Ω → X)
    (hm : ∀ i, Measurable (draw i)) (hlaw : ∀ i, P.map (draw i) = F)
    (hi : Pairwise fun i j => IndepFun (draw i) (draw j) P)
    (hD : Measurable D) (hint : Integrable D (F.prod F)) :
    (∫ ω, distinctPairSum D (fun i => draw i ω) ∂P) =
      ((Fintype.card Member : ℝ) * (Fintype.card Member - 1)) * pairExpectation D F F := by
  have hpair (ij : Member × Member) (hij : ij.1 ≠ ij.2) :
      P.map (fun ω => (draw ij.1 ω, draw ij.2 ω)) = F.prod F := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hm ij.1).aemeasurable
      (hm ij.2).aemeasurable).1 (hi hij), hlaw, hlaw]
  unfold distinctPairSum
  rw [integral_finset_sum]
  · have hconst (ij : Member × Member)
        (hij : ij ∈ (Finset.univ : Finset Member).offDiag) :
        (∫ ω, D (draw ij.1 ω, draw ij.2 ω) ∂P) = pairExpectation D F F := by
      rw [pairExpectation, ← hpair ij (Finset.mem_offDiag.1 hij).2.2,
        integral_map_of_stronglyMeasurable ((hm ij.1).prodMk (hm ij.2)) hD.stronglyMeasurable]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, Finset.offDiag_card,
      Finset.card_univ, ← Nat.mul_sub_one, Nat.cast_mul]
    by_cases h : Fintype.card Member = 0
    · simp [h]
    · rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h), Nat.cast_one]
  · intro ij hij
    apply (integrable_map_measure hD.aestronglyMeasurable ((hm ij.1).prodMk (hm ij.2)).aemeasurable).1
    rwa [hpair ij (Finset.mem_offDiag.1 hij).2.2]

theorem expected_ensemble_scores [DecidableEq Member] {P : Measure Ω} [IsProbabilityMeasure P]
    (D : X × X → ℝ) (F : Measure X) (y : X) (draw : Member → Ω → X)
    (hm : ∀ i, Measurable (draw i)) (hlaw : ∀ i, P.map (draw i) = F)
    (hi : Pairwise fun i j => IndepFun (draw i) (draw j) P)
    (hD : Measurable D) (hy : Integrable (fun x => D (x, y)) F)
    (hFF : Integrable D (F.prod F)) (hn : 1 < Fintype.card Member) :
    (∫ ω, empiricalScore D (fun i => draw i ω) y ∂P) =
      score D F y + pairExpectation D F F / (2 * Fintype.card Member) ∧
    (∫ ω, unbiasedScore D (fun i => draw i ω) y ∂P) = score D F y := by
  have hmarg : Integrable (fun ω => observationSum D (fun i => draw i ω) y) P := by
    apply integrable_finset_sum
    intro i _
    have hfun : Measurable (fun x => D (x, y)) := hD.comp (measurable_id.prodMk measurable_const)
    apply (integrable_map_measure hfun.aestronglyMeasurable (hm i).aemeasurable).1
    rwa [hlaw]
  have hdiff : Integrable (fun ω => distinctPairSum D (fun i => draw i ω)) P := by
    apply integrable_finset_sum
    intro ij hij
    have hj := (Finset.mem_offDiag.1 hij).2.2
    apply (integrable_map_measure hD.aestronglyMeasurable ((hm ij.1).prodMk (hm ij.2)).aemeasurable).1
    rwa [(indepFun_iff_map_prod_eq_prod_map_map (hm ij.1).aemeasurable
      (hm ij.2).aemeasurable).1 (hi hj), hlaw, hlaw]
  have hc : 1 < (Fintype.card Member : ℝ) := by exact_mod_cast hn
  constructor
  · unfold empiricalScore score
    rw [integral_sub (hmarg.div_const _) (hdiff.div_const _), integral_div, integral_div,
      expected_observation_sum D F y draw hm hlaw hD hy, expected_distinct_sum D F draw hm hlaw hi hD hFF]
    field_simp [show (Fintype.card Member : ℝ) ≠ 0 by linarith]
    ring
  · unfold unbiasedScore score
    rw [integral_sub (hmarg.div_const _) (hdiff.div_const _), integral_div, integral_div,
      expected_observation_sum D F y draw hm hlaw hD hy, expected_distinct_sum D F draw hm hlaw hi hD hFF]
    field_simp [show (Fintype.card Member : ℝ) ≠ 0 by linarith,
      show (Fintype.card Member : ℝ) - 1 ≠ 0 by linarith]

end

end GeoLean.Statistics.EnergyScore

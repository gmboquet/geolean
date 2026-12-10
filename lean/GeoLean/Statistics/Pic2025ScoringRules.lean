import GeoLean.Statistics.VariogramScore
import GeoLean.Statistics.KernelFeatureScore
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Pic et al. (2025), aggregation and transformation

Original DOI 10.5194/ascmo-11-23-2025. The transformations and scores in
Propositions 1 and 2 are measurable and have finite expected scores on the
chosen family. Proposition 3 uses the integrable Hilbert feature map and a
Hilbert basis, which may only be enumerated when it is countable.
-/

namespace GeoLean.Statistics.Pic2025ScoringRules

open MeasureTheory ProbabilityTheory
open ProperScoreComposition
open scoped BigOperators InnerProductSpace ENNReal

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Proposition 1 and the pushforward identity in Appendix E1. -/
theorem proposition_1 (T : X → Y) (meas : Measurable T) (S : Score Y)
    (family : Set (Measure X)) (proper : ProperOn S ((fun P => P.map T) '' family)) :
    ProperOn (transformed T S) family :=
  proper_transformed T meas S family proper

theorem proposition_1_strict [StandardBorelSpace X] [MeasurableSpace.CountablySeparated Y]
    (T : X → Y) (meas : Measurable T) (inj : Function.Injective T) (S : Score Y)
    (family : Set (Measure X)) (proper : StrictlyProperOn S ((fun P => P.map T) '' family)) :
    StrictlyProperOn (transformed T S) family := by
  refine strictly_proper_transformed T meas S family proper ?_
  intro P _ Q _ h
  have emb := meas.measurableEmbedding inj
  ext s hs
  have hval := congrArg (fun m : Measure Y => m (T '' s)) h
  simpa only [emb.map_apply, inj.preimage_image] using hval

/-- Proposition 2. Strictness is preserved by a positive identifying component. -/
theorem proposition_2 {J : Type*} [Fintype J] (S : J → Score X) (w : J → ℝ)
    (family : Set (Measure X)) (proper : ∀ j, ProperOn (S j) family) (hw : ∀ j, 0 ≤ w j) :
    ProperOn (aggregate S w) family ∧
      ((∃ j, 0 < w j ∧ StrictlyProperOn (S j) family) →
        StrictlyProperOn (aggregate S w) family) := by
  refine ⟨proper_aggregate S w family proper hw, ?_⟩
  rintro ⟨j, hj, hstrict⟩
  exact strictly_proper_aggregate S w family proper hw j hj hstrict

/-- Appendix C allows components with different codomains and scores. -/
theorem corollary_2 {J : Type*} [Fintype J] {Target : J → Type*} [∀ j, MeasurableSpace (Target j)]
    (T : ∀ j, X → Target j) (S : ∀ j, Score (Target j)) (w : J → ℝ)
    (family : Set (Measure X)) (meas : ∀ j, Measurable (T j))
    (proper : ∀ j, ProperOn (S j) ((fun P => P.map (T j)) '' family)) (hw : ∀ j, 0 ≤ w j) :
    ProperOn (aggregate (fun j => transformed (T j) (S j)) w) family :=
  (proposition_2 _ w family (fun j => proposition_1 _ (meas j) _ family (proper j)) hw).1

/-- Equation (13) and Appendix B2.4. The excess expectation is the weighted
squared error between the forecast and truth powered-difference means. -/
theorem variogram_expected_gap {Site : Type*} [Fintype Site] (order : ℝ) (ho : 0 < order)
    (weight : Site × Site → ℝ) (P Q : Measure (Site → ℝ))
    (hQ : Q ∈ VariogramScore.lawFamily order) :
    (∫ y, VariogramScore.score order weight P y ∂Q) -
        (∫ y, VariogramScore.score order weight Q y ∂Q) =
      ∑ pair, weight pair *
        ((∫ x, VariogramScore.differencePower order pair x ∂Q) -
          ∫ x, VariogramScore.differencePower order pair x ∂P) ^ 2 :=
  VariogramScore.expected_gap order ho weight P Q hQ

/-- With an integrable Hilbert feature map, the score in Eq. (D1) is half
the sum of transformed squared errors, with summability from Parseval. -/
theorem proposition_3_with_basis {I H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (basis : HilbertBasis I ℝ H)
    (feature : X → H) (P : Measure X) (y : X) (hf : Integrable feature P) :
    HasSum (fun i => ((∫ x, ⟪basis i, feature x⟫_ℝ ∂P) - ⟪basis i, feature y⟫_ℝ) ^ 2)
      (2 * KernelFeatureScore.meanScore feature P y) ∧
    KernelFeatureScore.meanScore feature P y =
      (1 / 2) * (∫ x, ∫ z, KernelFeatureScore.featureKernel feature x z ∂P ∂P) +
        (1 / 2) * KernelFeatureScore.featureKernel feature y y -
          ∫ x, KernelFeatureScore.featureKernel feature x y ∂P :=
  ⟨KernelFeatureScore.coordinate_series basis feature P y hf,
    KernelFeatureScore.kernel_expectations feature P y hf⟩

/-- Appendices B1.8 and B2.5 need entropy of the truth density with the
negative logarithmic sign. Both log terms are integrable under the truth. -/
theorem log_score_adds_truth_entropy (truth : Measure X) (f g : X → ℝ)
    (hf : ∀ᵐ x ∂truth, 0 < f x) (hg : ∀ᵐ x ∂truth, 0 < g x)
    (hfint : Integrable (fun x => Real.log (f x)) truth)
    (hgint : Integrable (fun x => Real.log (g x)) truth) :
    (∫ x, -Real.log (f x) ∂truth) =
      (∫ x, Real.log (g x / f x) ∂truth) - ∫ x, Real.log (g x) ∂truth := by
  have hlog : (fun x => Real.log (g x / f x)) =ᵐ[truth]
      (fun x => Real.log (g x) - Real.log (f x)) := by
    filter_upwards [hf, hg] with x hfx hgx using Real.log_div hgx.ne' hfx.ne'
  rw [integral_neg, integral_congr_ae hlog, integral_sub hgint hfint]
  ring

/-- The rank-one kernel of the identity map gives score 1/2 on a forecast
point mass at zero and observation one. Omitting the half changes the score. -/
theorem missing_half_changes_rank_one_score :
    KernelFeatureScore.meanScore (fun x : ℝ => x) (Measure.dirac 0) 1 = 1 / 2 ∧
    (0 - 1 : ℝ) ^ 2 = 1 := by
  norm_num [KernelFeatureScore.meanScore, integral_dirac, Real.norm_eq_abs]

/-- The expected spatial patch mean in Appendix F3 averages the site means. -/
theorem patch_mean_expectation {Site : Type*} (patch : Finset Site)
    (wind : Site → X → ℝ) (P : Measure X) (h : ∀ s ∈ patch, Integrable (wind s) P) :
    (∫ y, (∑ s ∈ patch, wind s y) / (patch.card : ℝ) ∂P) =
      (∑ s ∈ patch, ∫ y, wind s y ∂P) / patch.card := by
  rw [integral_div, integral_finset_sum _ h]

theorem printed_patch_mean_missing_normalization :
    let patch : Finset (Fin 2) := Finset.univ
    (∑ _ ∈ patch, (1 : ℝ)) / patch.card = 1 ∧ (∑ _ ∈ patch, (1 : ℝ)) = 2 := by
  norm_num [Fin.sum_univ_two]

end

end GeoLean.Statistics.Pic2025ScoringRules

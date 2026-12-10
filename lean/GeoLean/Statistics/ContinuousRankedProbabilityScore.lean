import GeoLean.Statistics.EnergyScore
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.CDF

/-!
# Continuous ranked probability score on real probability laws

The threshold integral and the absolute-distance expectation agree
for laws with finite first moments. Fubini applies because the threshold
mismatch integrates to the absolute distance for each pair.
-/

namespace GeoLean.Statistics.ContinuousRankedProbabilityScore

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

noncomputable section

def threshold (x t : ℝ) : ℝ := if x ≤ t then 1 else 0

def cdf (F : Measure ℝ) (t : ℝ) : ℝ := F.real (Iic t)

def score (F : Measure ℝ) (y : ℝ) : ℝ :=
  ∫ t : ℝ, (cdf F t - threshold y t)^2

def distance (xy : ℝ × ℝ) : ℝ := |xy.1 - xy.2|

def mismatch (xy : ℝ × ℝ) (t : ℝ) : ℝ :=
  threshold xy.1 t * (1 - threshold xy.2 t) +
    (1 - threshold xy.1 t) * threshold xy.2 t

def cdfMismatch (F G : Measure ℝ) (t : ℝ) : ℝ :=
  cdf F t * (1 - cdf G t) + (1 - cdf F t) * cdf G t

theorem threshold_measurable {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a => threshold (f a) (g a) := by
  unfold threshold
  exact Measurable.ite (measurableSet_le hf hg) measurable_const measurable_const

theorem measurable_distance : Measurable distance := by
  unfold distance
  fun_prop

theorem integrable_distance {F G : Measure ℝ} [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hF : Integrable id F) (hG : Integrable id G) : Integrable distance (F.prod G) := by
  have h : EnergyScore.normPower (E := ℝ) 1 = distance := by
    funext xy
    simp [EnergyScore.normPower, distance, Real.norm_eq_abs]
  rw [← h]
  exact EnergyScore.normPower_integrable (F := F) (G := G) 1 one_pos
    (by simpa only [Real.rpow_one, id_eq] using hF.norm)
    (by simpa only [Real.rpow_one, id_eq] using hG.norm)

theorem integrable_distance_observation {F : Measure ℝ} [IsProbabilityMeasure F]
    (hF : Integrable id F) (y : ℝ) : Integrable (fun x => distance (x, y)) F := by
  simpa only [distance, EnergyScore.normPower, Real.rpow_one, Real.norm_eq_abs] using
    EnergyScore.normPower_observation_integrable (F := F) 1 one_pos
      (by simpa only [Real.rpow_one, id_eq] using hF.norm) y

theorem mismatch_eq_indicator (x y : ℝ) (hxy : x ≤ y) :
    mismatch (x, y) = (Ico x y).indicator (fun _ => 1) := by
  funext t
  by_cases hx : x ≤ t
  · by_cases hy : y ≤ t
    · simp [mismatch, threshold, hx, hy, Ico, not_lt_of_ge hy]
    · simp [mismatch, threshold, hx, hy, Ico, lt_of_not_ge hy]
  · have hy : ¬y ≤ t := fun h => hx (hxy.trans h)
    simp [mismatch, threshold, hx, hy, Ico]

private theorem mismatch_swap (x y : ℝ) : mismatch (y, x) = mismatch (x, y) := by
  funext t
  unfold mismatch
  dsimp only
  ring

theorem mismatch_integrable_and_integral (xy : ℝ × ℝ) :
    Integrable (mismatch xy) volume ∧ (∫ t, mismatch xy t) = distance xy := by
  have h (x y : ℝ) (hxy : x ≤ y) :
      Integrable (mismatch (x, y)) volume ∧ (∫ t, mismatch (x, y) t) = y - x := by
    rw [mismatch_eq_indicator x y hxy]
    refine ⟨(integrable_indicator_iff measurableSet_Ico).2
      (integrableOn_const (by simp [Real.volume_Ico])), ?_⟩
    change (∫ t, (Ico x y).indicator (1 : ℝ → ℝ) t) = _
    rw [integral_indicator_one measurableSet_Ico, Measure.real, Real.volume_Ico,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)]
  obtain ⟨x, y⟩ := xy
  rcases le_total x y with hxy | hyx
  · simpa only [distance, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub] using h x y hxy
  · rw [← mismatch_swap x y]
    simpa only [distance, abs_of_nonneg (sub_nonneg.mpr hyx)] using h y x hyx

private theorem integral_threshold (F : Measure ℝ) (t : ℝ) :
    (∫ x, threshold x t ∂F) = cdf F t := by
  have h : (fun x => threshold x t) = (Iic t).indicator (fun _ => 1) := by
    funext x
    simp [threshold, Set.indicator]
  rw [h]
  exact integral_indicator_one measurableSet_Iic

private theorem integrable_threshold (F : Measure ℝ) [IsFiniteMeasure F] (t : ℝ) :
    Integrable (fun x => threshold x t) F := by
  have h : (fun x => threshold x t) = (Iic t).indicator (fun _ => 1) := by
    funext x
    simp [threshold, Set.indicator]
  rw [h]
  exact (integrable_const _).indicator measurableSet_Iic

theorem integral_mismatch_at_threshold (F G : Measure ℝ)
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (t : ℝ) :
    (∫ xy, mismatch xy t ∂F.prod G) = cdfMismatch F G t := by
  have h₁ := integrable_threshold F t
  have h₂ := integrable_threshold G t
  have hF : Integrable (fun x => 1 - threshold x t) F := (integrable_const (1 : ℝ)).sub h₁
  have hG : Integrable (fun x => 1 - threshold x t) G := (integrable_const (1 : ℝ)).sub h₂
  change (∫ xy : ℝ × ℝ, threshold xy.1 t * (1 - threshold xy.2 t) +
    (1 - threshold xy.1 t) * threshold xy.2 t ∂F.prod G) = _
  rw [integral_add (h₁.mul_prod hG) (hF.mul_prod h₂),
    integral_prod_mul (fun x => threshold x t) (fun x => 1 - threshold x t),
    integral_prod_mul (fun x => 1 - threshold x t) (fun x => threshold x t),
    integral_sub (integrable_const _) h₁, integral_sub (integrable_const _) h₂]
  simp [integral_threshold, cdfMismatch]

theorem cdf_mismatch_integrable_and_integral (F G : Measure ℝ)
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (hF : Integrable id F) (hG : Integrable id G) :
    Integrable (cdfMismatch F G) volume ∧
      (∫ t, cdfMismatch F G t) = EnergyScore.pairExpectation distance F G := by
  let f : (ℝ × ℝ) × ℝ → ℝ := fun arg => mismatch arg.1 arg.2
  have hm₁ : Measurable (fun arg : (ℝ × ℝ) × ℝ => threshold arg.1.1 arg.2) :=
    threshold_measurable (measurable_fst.comp measurable_fst) measurable_snd
  have hm₂ : Measurable (fun arg : (ℝ × ℝ) × ℝ => threshold arg.1.2 arg.2) :=
    threshold_measurable (measurable_snd.comp measurable_fst) measurable_snd
  have hm : Measurable f := (hm₁.mul (measurable_const.sub hm₂)).add ((measurable_const.sub hm₁).mul hm₂)
  have hnorm (xy : ℝ × ℝ) (t : ℝ) : ‖f (xy, t)‖ = mismatch xy t := by
    apply Real.norm_of_nonneg
    rcases xy with ⟨x, y⟩
    by_cases hx : x ≤ t <;> by_cases hy : y ≤ t <;> norm_num [f, mismatch, threshold, hx, hy]
  have hi : Integrable f ((F.prod G).prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).2
    refine ⟨ae_of_all _ fun xy => (mismatch_integrable_and_integral xy).1, ?_⟩
    simp_rw [hnorm, fun xy => (mismatch_integrable_and_integral xy).2]
    exact integrable_distance hF hG
  have heq (t : ℝ) : (∫ xy, f (xy, t) ∂F.prod G) = cdfMismatch F G t :=
    integral_mismatch_at_threshold F G t
  constructor
  · simpa only [heq] using hi.integral_prod_right
  · simp_rw [← heq, ← integral_prod_symm f hi, integral_prod f hi]
    simp_rw [f, fun xy => (mismatch_integrable_and_integral xy).2, EnergyScore.pairExpectation]

theorem cdf_dirac (y t : ℝ) : cdf (Measure.dirac y) t = threshold y t := by
  by_cases h : y ≤ t <;>
    simp [cdf, Measure.real, Measure.dirac_apply' _ measurableSet_Iic, Set.indicator, threshold, h]

theorem score_eq_energy (F : Measure ℝ) [IsProbabilityMeasure F] (hF : Integrable id F) (y : ℝ) :
    score F y = EnergyScore.score distance F y := by
  let G := Measure.dirac y
  have hG : Integrable id G := integrable_dirac (by simp)
  have ⟨hFG, heFG⟩ := cdf_mismatch_integrable_and_integral F G hF hG
  have ⟨hFF, heFF⟩ := cdf_mismatch_integrable_and_integral F F hF hF
  have h (t : ℝ) : (cdf F t - threshold y t)^2 =
      cdfMismatch F G t - cdfMismatch F F t / 2 := by
    simp only [cdfMismatch, G, cdf_dirac]
    by_cases ht : y ≤ t <;> simp [threshold, ht] <;> ring
  have hcross : EnergyScore.pairExpectation distance F G = ∫ x, distance (x, y) ∂F := by
    rw [EnergyScore.pairExpectation, integral_prod _ (integrable_distance hF hG)]
    simp [G]
  unfold score EnergyScore.score
  simp_rw [h]
  rw [integral_sub hFG (hFF.div_const _), integral_div, heFG, heFF, hcross]


theorem ensemble_cdf {Member : Type*} [Fintype Member] (x : Member → ℝ) (t : ℝ) :
    cdf (SquaredFeatureScore.ensemble x) t = (∑ i, threshold (x i) t) / Fintype.card Member := by
  rw [← integral_threshold, SquaredFeatureScore.integral_ensemble]

theorem ensemble_probability {Member : Type*} [Fintype Member] [Nonempty Member]
    (x : Member → ℝ) : IsProbabilityMeasure (SquaredFeatureScore.ensemble x) := by
  constructor
  simp [SquaredFeatureScore.ensemble, Measure.smul_apply, Measure.finset_sum_apply, nsmul_eq_mul,
    ENNReal.inv_mul_cancel, Fintype.card_ne_zero]

theorem ensemble_integrable_id {Member : Type*} [Fintype Member] [Nonempty Member]
    (x : Member → ℝ) : Integrable id (SquaredFeatureScore.ensemble x) := by
  unfold SquaredFeatureScore.ensemble
  exact (integrable_finset_sum_measure.2 fun _ _ => integrable_dirac (by simp)).smul_measure (by
    simp [Fintype.card_ne_zero])

theorem score_integrable {F G : Measure ℝ} [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hF : Integrable id F) (hG : Integrable id G) : Integrable (score F) G := by
  rw [funext (score_eq_energy F hF)]
  exact (integrable_distance hF hG).integral_prod_right.sub (integrable_const _)


theorem cdf_gap_integrable_and_integral (F G : Measure ℝ)
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (hF : Integrable id F) (hG : Integrable id G) :
    Integrable (fun t => (cdf F t - cdf G t)^2) volume ∧
      (∫ t, (cdf F t - cdf G t)^2) =
        EnergyScore.pairExpectation distance F G -
          (EnergyScore.pairExpectation distance F F + EnergyScore.pairExpectation distance G G) / 2 := by
  obtain ⟨hFG, heFG⟩ := cdf_mismatch_integrable_and_integral F G hF hG
  obtain ⟨hFF, heFF⟩ := cdf_mismatch_integrable_and_integral F F hF hF
  obtain ⟨hGG, heGG⟩ := cdf_mismatch_integrable_and_integral G G hG hG
  have he (t : ℝ) : (cdf F t - cdf G t)^2 =
      cdfMismatch F G t - (cdfMismatch F F t + cdfMismatch G G t) / 2 := by
    unfold cdfMismatch
    ring
  simp_rw [he]
  have hdiv : Integrable (fun t => (cdfMismatch F F t + cdfMismatch G G t) / 2) volume :=
    (hFF.add hGG).div_const _
  refine ⟨hFG.sub hdiv, ?_⟩
  rw [integral_sub hFG hdiv, integral_div, integral_add hFF hGG,
    heFG, heFF, heGG]

theorem expected_score_gap (F G : Measure ℝ)
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (hF : Integrable id F) (hG : Integrable id G) :
    (∫ y, score F y ∂G) - (∫ y, score G y ∂G) = ∫ t, (cdf F t - cdf G t)^2 := by
  simp_rw [score_eq_energy F hF, score_eq_energy G hG]
  have h := EnergyScore.twice_expected_gap distance F G
    (integrable_distance hF hG) (integrable_distance hG hG)
  rw [(cdf_gap_integrable_and_integral F G hF hG).2]
  linarith

theorem strict_expected_score_gap (F G : Measure ℝ) [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hF : Integrable id F) (hG : Integrable id G) (hne : F ≠ G) :
    (∫ y, score G y ∂G) < ∫ y, score F y ∂G := by
  have hE := expected_score_gap F G hF hG
  suffices h : 0 < ∫ t, (cdf F t - cdf G t)^2 by linarith
  let gap := fun t => (cdf F t - cdf G t)^2
  have hdf : cdf F ≠ cdf G := by
    intro heq
    apply hne
    apply Measure.eq_of_cdf
    apply StieltjesFunction.ext
    intro t
    simpa only [ProbabilityTheory.cdf_eq_real, cdf] using congrFun heq t
  obtain ⟨t, ht⟩ := Function.ne_iff.mp hdf
  have htpos : 0 < gap t := sq_pos_of_ne_zero (sub_ne_zero.mpr ht)
  have hcont : ContinuousWithinAt gap (Ici t) t := by
    have h (P : Measure ℝ) [IsProbabilityMeasure P] : ContinuousWithinAt (cdf P) (Ici t) t :=
      (ProbabilityTheory.cdf P).right_continuous t |>.congr
        (fun x _ => ProbabilityTheory.cdf_eq_real P x |>.symm)
        (ProbabilityTheory.cdf_eq_real P t).symm
    exact ((h F).sub (h G)).pow 2
  have hnear : ∀ᶠ x in nhdsWithin t (Ici t), 0 < gap x :=
    (tendsto_order.1 hcont).1 0 htpos
  obtain ⟨δ, hδ, hclose⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hnear)
  have hs : Ioo t (t + δ) ⊆ Function.support gap := by
    intro x hx
    have hdist : dist x t < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
      linarith [hx.2]
    exact (hclose hdist hx.1.le).ne'
  apply (integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) (cdf_gap_integrable_and_integral F G hF hG).1).2
  exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; simp [hδ]) (measure_mono hs)


theorem weighted_threshold_absolute_integral {Member : Type*} [Fintype Member]
    (w x : Member → ℝ) (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) (y : ℝ) :
    (∫ t : ℝ, |(∑ i, w i * threshold (x i) t) - threshold y t|) =
      ∑ i, w i * distance (x i, y) := by
  have h (t : ℝ) : |(∑ i, w i * threshold (x i) t) - threshold y t| =
      ∑ i, w i * mismatch (x i, y) t := by
    have hlo : 0 ≤ ∑ i, w i * threshold (x i) t := Finset.sum_nonneg fun i _ =>
      mul_nonneg (hw i) (by unfold threshold; split <;> norm_num)
    have hhi : (∑ i, w i * threshold (x i) t) ≤ 1 := by
      rw [← hw₁]
      refine Finset.sum_le_sum fun i _ => ?_
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (show threshold (x i) t ≤ 1 by unfold threshold; split <;> norm_num) (hw i)
    by_cases hy : y ≤ t
    · have hyt : threshold y t = 1 := if_pos hy
      rw [hyt, abs_of_nonpos (sub_nonpos.mpr hhi)]
      simp only [mismatch, hyt, sub_self, mul_zero, mul_one, zero_add, mul_sub,
        Finset.sum_sub_distrib, hw₁, neg_sub]
    · have hyt : threshold y t = 0 := if_neg hy
      rw [hyt, sub_zero, abs_of_nonneg hlo]
      simp only [mismatch, hyt, sub_zero, mul_zero, mul_one, add_zero]
  simp_rw [h]
  rw [integral_finset_sum _ fun i _ => ((mismatch_integrable_and_integral (x i, y)).1).const_mul _]
  simp_rw [integral_const_mul, fun i => (mismatch_integrable_and_integral (x i, y)).2]

theorem median_minimizes_absolute_error (F : Measure ℝ) [IsProbabilityMeasure F]
    (hF : Integrable id F) (m : ℝ) (h₀ : F.real (Iio m) ≤ 1 / 2) (h₁ : 1 / 2 ≤ cdf F m)
    (z : ℝ) : (∫ x, distance (x, m) ∂F) ≤ ∫ x, distance (x, z) ∂F := by
  have h (y : ℝ) : Integrable (cdfMismatch F (Measure.dirac y)) volume ∧
      (∫ t, cdfMismatch F (Measure.dirac y) t) = ∫ x, distance (x, y) ∂F := by
    have hY : Integrable id (Measure.dirac y) := integrable_dirac (by simp)
    obtain ⟨hi, he⟩ := cdf_mismatch_integrable_and_integral F (Measure.dirac y) hF hY
    refine ⟨hi, ?_⟩
    rw [he, EnergyScore.pairExpectation, integral_prod _ (integrable_distance hF hY)]
    simp
  rw [← (h m).2, ← (h z).2]
  apply integral_mono (h m).1 (h z).1
  intro t
  simp only [cdfMismatch, cdf_dirac]
  by_cases hm : m ≤ t <;> by_cases hz : z ≤ t
  · simp [threshold, hm, hz]
  · have ht : (1 : ℝ) / 2 ≤ cdf F t := h₁.trans (measureReal_mono (Iic_subset_Iic.mpr hm))
    simp [threshold, hm, hz]
    linarith
  · have ht : cdf F t ≤ (1 : ℝ) / 2 := (measureReal_mono
      (show Iic t ⊆ Iio m from fun a ha => lt_of_le_of_lt ha (lt_of_not_ge hm))).trans h₀
    simp [threshold, hm, hz]
    linarith
  · simp [threshold, hm, hz]

end

end GeoLean.Statistics.ContinuousRankedProbabilityScore

import GeoLean.Hydrology.Knoben2019Contours
import GeoLean.Hydrology.Knoben2019Offsets
import GeoLean.Statistics.ExactForecastEfficiency

/-!
# The score theory of Knoben, Freer and Woods (2019)

DOI `10.5194/hess-23-4323-2019`. Sections 1–3 and Appendix A use finite
aligned records and synthetic component triples. The observed-mean KGE
benchmark uses the source's explicit convention `r = 0`; ordinary Pearson
correlation has zero denominator for that constant predictor.
-/

namespace GeoLean.Hydrology.Knoben2019Theory

open GeoLean.Statistics.ForecastEfficiency GeoLean.Statistics.ExactForecastEfficiency
open GeoLean.Statistics.AffineForecastScores (affine pairedKge_affine mse_affine scaledKge)
open GeoLean.Hydrology.Knoben2019Efficiency GeoLean.Hydrology.Knoben2019Contours
open GeoLean.Hydrology.Knoben2019Offsets
open scoped BigOperators

variable {Index : Type*} [Fintype Index] [Nonempty Index]

omit [Nonempty Index] in
/-- Equations (2)–(3) on nonconstant paired discharge records. -/
theorem paired_kge_components (sim obs : Index → ℝ) (hs : 0 < variance sim)
    (ho : 0 < variance obs) (hm : mean obs ≠ 0) :
    pairedKge sim obs = some (kgeComponents (pearson sim obs)
      (standardDeviation sim / standardDeviation obs) (mean sim / mean obs)) := by
  rw [pairedKge, if_pos ⟨Real.sqrt_pos.mpr hs, Real.sqrt_pos.mpr ho, hm⟩]

/-- Eq. (1) compares predictive error to that of the observed-mean series. -/
theorem nse_improves_on_mean_flow (sim obs : Index → ℝ) (ho : 0 < variance obs) :
    0 < nse sim obs ↔ mse sim obs < mse (fun _ => mean obs) obs := by
  rw [← mean_flow_nse obs ho.ne']
  exact nse_above_benchmark_iff sim obs (fun _ => mean obs) ho

theorem nse_mean_flow_comparisons (sim obs : Index → ℝ) (ho : 0 < variance obs) :
    (nse sim obs = 0 ↔ mse sim obs = mse (fun _ => mean obs) obs) ∧
    (nse sim obs < 0 ↔ mse (fun _ => mean obs) obs < mse sim obs) := by
  have hp := nse_improves_on_mean_flow sim obs ho
  have hn : nse sim obs < 0 ↔ mse (fun _ => mean obs) obs < mse sim obs := by
    rw [← mean_flow_nse obs ho.ne']
    exact nse_above_benchmark_iff (fun _ => mean obs) obs sim ho
  refine ⟨?_, hn⟩
  constructor
  · intro he
    exact le_antisymm (le_of_not_gt fun h => (ne_of_lt (hn.mpr h)) he)
      (le_of_not_gt fun h => (ne_of_gt (hp.mpr h)) he)
  · intro he
    exact le_antisymm (le_of_not_gt fun h => (ne_of_lt (hp.mp h)) he)
      (le_of_not_gt fun h => (ne_of_gt (hn.mp h)) he)

/-- Sections 2–3: the exact incumbent score precedes zero in score order. -/
theorem kge_mean_flow_cutoff : 1 - Real.sqrt 2 < (-41 / 100 : ℝ) ∧
    ∀ score : ℝ, 0 ≤ score → 1 - Real.sqrt 2 < score := by
  have h : (141 / 100 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 141 / 100 by norm_num)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by norm_num)
  exact ⟨by linarith, fun score hs => by linarith⟩

/-- The comparison thresholds in the source round the exact midpoint
of each mean-flow baseline and the ideal score. -/
theorem classification_midpoints :
    ((0 : ℝ) + 1) / 2 = 1 / 2 ∧
    (29 / 100 : ℝ) < ((1 - Real.sqrt 2) + 1) / 2 ∧
    ((1 - Real.sqrt 2) + 1) / 2 < 3 / 10 := by
  have hLower : (7 / 5 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 7 / 5 by norm_num)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by norm_num)
  have hUpper : Real.sqrt 2 < (71 / 50 : ℝ) := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 71 / 50 by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨by norm_num, by linarith, by linarith⟩

/-- Appendix A: the observation CV influences NSE independently of KGE
whenever the mean-ratio component departs from one. -/
theorem appendix_nse_strictly_increases_with_cv (r a b : ℝ) {cv₁ cv₂ : ℝ}
    (h₁ : 0 < cv₁) (hcv : cv₁ < cv₂) (hb : b ≠ 1) :
    appendixNse r a b cv₁ < appendixNse r a b cv₂ := by
  have h₂ : 0 < cv₂ := h₁.trans hcv
  have hsquares : cv₁^2 < cv₂^2 := by nlinarith [mul_pos (sub_pos.mpr hcv) (add_pos h₁ h₂)]
  have hpenalty : (b - 1)^2 / cv₂^2 < (b - 1)^2 / cv₁^2 :=
    (div_lt_div_iff_of_pos_left (sq_pos_of_ne_zero (sub_ne_zero.mpr hb)) (sq_pos_of_pos h₂)
      (sq_pos_of_pos h₁)).2 hsquares
  exact sub_lt_sub_left hpenalty _

/-- The red surface in Figure S1 is the Appendix A equation at NSE zero.
For a fixed correlation its cross-section is a scaled circle in `(a, b)`. -/
theorem supplemental_nse_contour (r a b cv : ℝ) :
    appendixNse r a b cv = 0 ↔ (a - r)^2 + ((b - 1) / cv)^2 = r^2 := by
  rw [appendixNse, div_pow]
  constructor <;> intro h <;> nlinarith only [h]

/-- Section 3.3: above the chosen benchmark, the interval up to the ideal
score is affinely mapped to the unit interval. -/
theorem skill_score_unit_interval (score benchmark : ℝ) (hb : benchmark < 1) :
    (0 ≤ skillScore score benchmark ∧ skillScore score benchmark ≤ 1) ↔
      benchmark ≤ score ∧ score ≤ 1 := by
  have h : 0 < 1 - benchmark := sub_pos.mpr hb
  rw [skillScore, le_div_iff₀ h, div_le_iff₀ h, zero_mul, one_mul,
    sub_nonneg, sub_le_sub_iff_right]

private def exampleObs : Fin 2 → ℝ := ![1, 3]

private theorem example_mean : mean exampleObs = 2 := by
  norm_num [exampleObs, mean, Fintype.expect_eq_sum_div_card, Fin.sum_univ_two]

private theorem example_variance : variance exampleObs = 1 := by
  rw [variance, example_mean]
  norm_num [exampleObs, Fintype.expect_eq_sum_div_card, Fin.sum_univ_two]

private theorem example_affine_scores (gain offset : ℝ) (hg : 0 < gain) :
    nse (affine gain offset exampleObs) exampleObs =
      1 - ((gain - 1)^2 + ((gain - 1) * 2 + offset)^2) ∧
    pairedKge (affine gain offset exampleObs) exampleObs =
      some (kgeComponents 1 gain (gain + offset / 2)) := by
  constructor
  · rw [nse, mse_affine, example_mean, example_variance, mul_one, div_one]
  · rw [pairedKge_affine _ _ _ hg (by rw [example_variance]; norm_num)
      (by rw [example_mean]; norm_num), example_mean]

/-- Section 3.1, both directions of nonuniqueness on actual paired
nonnegative discharge series with one common observation record. -/
theorem nonunique_paired_scores :
    ∃ obs s₁ s₂ s₃ : Fin 2 → ℝ,
      (∀ i, 0 < obs i ∧ 0 < s₁ i ∧ 0 < s₂ i ∧ 0 < s₃ i) ∧
      pairedKge s₁ obs = some (1 / 2) ∧ pairedKge s₂ obs = some (1 / 2) ∧
      pairedKge s₃ obs = some (3 / 4) ∧ nse s₁ obs = 0 ∧
      nse s₂ obs = 3 / 4 ∧ nse s₃ obs = 3 / 4 := by
  refine ⟨exampleObs, affine 1 1 exampleObs, affine (1 / 2) 1 exampleObs,
    affine 1 (1 / 2) exampleObs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [exampleObs, affine]
  all_goals first
    | rw [(example_affine_scores _ _ (by norm_num)).1]; norm_num
    | rw [(example_affine_scores _ _ (by norm_num)).2]; norm_num [kgeComponents]

/-- A negative score can outperform the mean-flow benchmark on a valid
paired record, as claimed in Section 3.2. -/
theorem negative_kge_can_outperform_mean_flow :
    ∃ sim obs : Fin 2 → ℝ, pairedKge sim obs = some (-1 / 4) ∧
      1 - Real.sqrt 2 < (-1 / 4 : ℝ) ∧ (-1 / 4 : ℝ) < 0 := by
  refine ⟨affine 1 (5 / 2) exampleObs, exampleObs, ?_, ?_, by norm_num⟩
  · rw [(example_affine_scores _ _ (by norm_num)).2]
    norm_num [kgeComponents]
  · have h : (1 - Real.sqrt 2 : ℝ) < -41 / 100 := kge_mean_flow_cutoff.1
    linarith

/-- Complete mathematical claims for the paired-score workflow, alongside
the synthetic component evaluation used to compare the two benchmarks. -/
structure Claims (sim obs : Index → ℝ) (offset r a b cv benchmark score variabilityWeight : ℝ) : Prop where
  nseEquation : nse sim obs = 1 -
    (∑ i, (sim i - obs i)^2) / (∑ i, (obs i - mean obs)^2)
  kgeEquation : pairedKge sim obs = some (kgeComponents (pearson sim obs)
    (standardDeviation sim / standardDeviation obs) (mean sim / mean obs))
  nseUpperBound : nse sim obs ≤ 1
  kgeUpperBound : ∀ r a b, kgeComponents r a b ≤ 1
  nsePerfect : nse sim obs = 1 ↔ sim = obs
  kgePerfect : pairedKge sim obs = some 1 ↔ sim = obs
  meanBenchmark : nse (fun _ => mean obs) obs = 0 ∧ pairedKge (fun _ => mean obs) obs = none ∧
    kgeComponents 0 (standardDeviation (fun _ : Index => mean obs) / standardDeviation obs)
      (mean (fun _ : Index => mean obs) / mean obs) = 1 - Real.sqrt 2
  nseMeanComparison : 0 < nse sim obs ↔ mse sim obs < mse (fun _ => mean obs) obs
  nseOtherComparisons : (nse sim obs = 0 ↔ mse sim obs = mse (fun _ => mean obs) obs) ∧
    (nse sim obs < 0 ↔ mse (fun _ => mean obs) obs < mse sim obs)
  kgeCutoff : 1 - Real.sqrt 2 < (-41 / 100 : ℝ) ∧
    ∀ score : ℝ, 0 ≤ score → 1 - Real.sqrt 2 < score
  negativeKge : ∃ sim obs : Fin 2 → ℝ, pairedKge sim obs = some (-1 / 4) ∧
    1 - Real.sqrt 2 < (-1 / 4 : ℝ) ∧ (-1 / 4 : ℝ) < 0
  syntheticNonunique :
    (∃ r₁ a₁ b₁ r₂ a₂ b₂ : ℝ, kgeComponents r₁ a₁ b₁ = kgeComponents r₂ a₂ b₂ ∧
      appendixNse r₁ a₁ b₁ (1 / 2) ≠ appendixNse r₂ a₂ b₂ (1 / 2)) ∧
    (∃ r₁ a₁ b₁ r₂ a₂ b₂ : ℝ, appendixNse r₁ a₁ b₁ (1 / 2) = appendixNse r₂ a₂ b₂ (1 / 2) ∧
      kgeComponents r₁ a₁ b₁ ≠ kgeComponents r₂ a₂ b₂)
  pairedNonunique : ∃ obs s₁ s₂ s₃ : Fin 2 → ℝ,
    (∀ i, 0 < obs i ∧ 0 < s₁ i ∧ 0 < s₂ i ∧ 0 < s₃ i) ∧
    pairedKge s₁ obs = some (1 / 2) ∧ pairedKge s₂ obs = some (1 / 2) ∧
    pairedKge s₃ obs = some (3 / 4) ∧ nse s₁ obs = 0 ∧ nse s₂ obs = 3 / 4 ∧ nse s₃ obs = 3 / 4
  midpointThresholds : ((0 : ℝ) + 1) / 2 = 1 / 2 ∧
    (29 / 100 : ℝ) < ((1 - Real.sqrt 2) + 1) / 2 ∧
    ((1 - Real.sqrt 2) + 1) / 2 < 3 / 10
  offsetEquations : nse (affine 1 offset obs) obs = 1 - offset^2 / variance obs ∧
    pairedKge (affine 1 offset obs) obs = some (1 - |offset / mean obs|)
  offsetComparison : ((1 / 2 : ℝ) < nse (affine 1 offset obs) obs ↔
      offset^2 < variance obs / 2) ∧
    (∃ kge, pairedKge (affine 1 offset obs) obs = some kge ∧
      ((3 / 10 : ℝ) < kge ↔ |offset / mean obs| < 7 / 10))
  scaledOffset : pairedKge (affine 1 offset obs) obs =
    some (scaledKge 1 variabilityWeight 1 1 1 (1 + offset / mean obs))
  printedWeightedExample : ∀ unweighted : ℝ,
    pairedKge (affine 1 (7 / 10) obs) obs = some unweighted →
    |unweighted - 3 / 100| ≤ 1 / 200 →
    ¬ |scaledKge 1 5 1 1 1 (1 + (7 / 10) / mean obs) - 81 / 100| ≤ 1 / 200
  skillOrdering : (0 < skillScore score benchmark ↔ benchmark < score) ∧
    (skillScore score benchmark = 0 ↔ score = benchmark) ∧
    (skillScore score benchmark < 0 ↔ score < benchmark) ∧ skillScore 1 benchmark = 1
  skillRange : (0 ≤ skillScore score benchmark ∧ skillScore score benchmark ≤ 1) ↔
    benchmark ≤ score ∧ score ≤ 1
  appendixEquation : nse sim obs = appendixNse (pearson sim obs)
    (standardDeviation sim / standardDeviation obs) (mean sim / mean obs)
    (standardDeviation obs / mean obs)
  cvEffect : ∀ cv' : ℝ, cv < cv' → b ≠ 1 → appendixNse r a b cv < appendixNse r a b cv'
  benchmarkRegions : (0 < appendixNse r a b cv ↔ a^2 + (b - 1)^2 / cv^2 < 2 * a * r) ∧
    (1 - Real.sqrt 2 < kgeComponents r a b ↔ (r - 1)^2 + (a - 1)^2 + (b - 1)^2 < 2)
  benchmarkContours : 0 < a →
    (appendixNse r a b cv = 0 ↔ r = (a^2 + (b - 1)^2 / cv^2) / (2 * a)) ∧
    (kgeComponents r a b = 1 - Real.sqrt 2 ↔ (r - 1)^2 + (a - 1)^2 + (b - 1)^2 = 2)
  zeroVariabilityContour : appendixNse r 0 b cv = 0 ↔ b = 1
  supplementalNseContour : appendixNse r a b cv = 0 ↔ (a - r)^2 + ((b - 1) / cv)^2 = r^2

theorem paper_theory (sim obs : Index → ℝ) (hs : 0 < variance sim) (ho : 0 < variance obs)
    (hm : mean obs ≠ 0) (offset r a b cv : ℝ) (hcv : 0 < cv)
    (benchmark score variabilityWeight : ℝ) (hb : benchmark < 1) :
    Claims sim obs offset r a b cv benchmark score variabilityWeight where
  nseEquation := nse_eq_printed_sum_ratio sim obs
  kgeEquation := paired_kge_components sim obs hs ho hm
  nseUpperBound := nse_le_one sim obs ho
  kgeUpperBound := kge_components_le_one
  nsePerfect := nse_eq_one_iff sim obs ho
  kgePerfect := paired_kge_eq_one_iff sim obs hs ho hm
  meanBenchmark := mean_flow_benchmarks obs ho hm
  nseMeanComparison := nse_improves_on_mean_flow sim obs ho
  nseOtherComparisons := nse_mean_flow_comparisons sim obs ho
  kgeCutoff := kge_mean_flow_cutoff
  negativeKge := negative_kge_can_outperform_mean_flow
  syntheticNonunique := synthetic_scores_do_not_determine_each_other
  pairedNonunique := nonunique_paired_scores
  midpointThresholds := classification_midpoints
  offsetEquations := constant_offset_scores obs offset ho hm
  offsetComparison := constant_offset_thresholds obs offset ho hm
  scaledOffset := variability_weight_preserves_offset_kge obs offset variabilityWeight ho hm
  printedWeightedExample := fun _ hscore hfigure => figure_one_g_scaled_score_discrepancy
    obs ho hm hscore hfigure
  skillOrdering := skill_score_comparisons hb
  skillRange := skill_score_unit_interval score benchmark hb
  appendixEquation := appendix_a_from_paired_flows sim obs hs ho hm
  cvEffect := fun _ hlt hne => appendix_nse_strictly_increases_with_cv r a b hcv hlt hne
  benchmarkRegions := mean_flow_benchmark_regions r a b cv
  benchmarkContours := mean_flow_benchmark_contours r a b cv
  zeroVariabilityContour := mean_flow_nse_contour_at_zero_variability r b cv hcv
  supplementalNseContour := supplemental_nse_contour r a b cv

end GeoLean.Hydrology.Knoben2019Theory

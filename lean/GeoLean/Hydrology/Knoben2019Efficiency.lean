import GeoLean.Statistics.ForecastEfficiency

/-!
# Knoben, Freer and Woods (2019), NSE and KGE

Original DOI 10.5194/hess-23-4323-2019, Eqs. (1)–(6), Section 3.3 and
Appendix A. These are metric identities on aligned discharge series. The
mean-flow benchmark uses the paper's separately declared correlation
convention because ordinary Pearson correlation has zero denominator there.
-/

namespace GeoLean.Hydrology.Knoben2019Efficiency

open GeoLean.Statistics.ForecastEfficiency
open scoped BigOperators

variable {Index : Type*} [Fintype Index]

noncomputable def appendixNse (r a b cv : ℝ) : ℝ :=
  2 * a * r - a^2 - (b - 1)^2 / cv^2

/-- Eq. (1) uses sums over paired time steps. The same nonzero count
cancels from the two empirical moments. -/
theorem nse_eq_printed_sum_ratio [Nonempty Index] (simulation observation : Index → ℝ) :
    nse simulation observation = 1 -
      (∑ i, (simulation i - observation i)^2) /
        (∑ i, (observation i - mean observation)^2) := by
  have hcard : (Fintype.card Index : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [nse, mse, variance, Fintype.expect_eq_sum_div_card,
    div_div_div_cancel_right₀ hcard]

/-- Substituting the paired moments into Eq. (A1) recovers Eq. (1). -/
theorem appendix_a_from_paired_flows [Nonempty Index]
    (simulation observation : Index → ℝ)
    (hvarianceSimulation : 0 < variance simulation)
    (hvarianceObservation : 0 < variance observation) (hmean : mean observation ≠ 0) :
    nse simulation observation =
      appendixNse (pearson simulation observation)
        (standardDeviation simulation / standardDeviation observation)
        (mean simulation / mean observation)
        (standardDeviation observation / mean observation) :=
  nse_eq_moment_ratios simulation observation hvarianceSimulation hvarianceObservation hmean

/-- The paper's mean-flow calculation for Eqs. (4)–(6). The value zero
for its correlation component is inserted explicitly. -/
theorem mean_flow_benchmarks [Nonempty Index] (observation : Index → ℝ)
    (hvariance : 0 < variance observation) (hmean : mean observation ≠ 0) :
    let forecast : Index → ℝ := fun _ => mean observation
    nse forecast observation = 0 ∧ pairedKge forecast observation = none ∧
      kgeComponents 0 (standardDeviation forecast / standardDeviation observation)
        (mean forecast / mean observation) = 1 - Real.sqrt 2 := by
  dsimp only
  refine ⟨mean_flow_nse observation hvariance.ne', ?_, ?_⟩
  · simp [pairedKge, standardDeviation, variance_constant]
  · rw [standardDeviation, variance_constant, mean_constant, div_self hmean, Real.sqrt_zero,
      zero_div]
    norm_num [kgeComponents]

noncomputable def skillScore (score benchmark : ℝ) : ℝ :=
  (score - benchmark) / (1 - benchmark)

/-- Section 3.3's score preserves the benchmark comparison when the
benchmark is strictly below the ideal score of one. -/
theorem skill_score_comparisons {score benchmark : ℝ} (hbenchmark : benchmark < 1) :
    (0 < skillScore score benchmark ↔ benchmark < score) ∧
    (skillScore score benchmark = 0 ↔ score = benchmark) ∧
    (skillScore score benchmark < 0 ↔ score < benchmark) ∧
    skillScore 1 benchmark = 1 := by
  have hdenom : 0 < 1 - benchmark := sub_pos.mpr hbenchmark
  simp [skillScore, hdenom, hdenom.ne', div_pos_iff_of_pos_right,
    div_lt_iff₀ hdenom, sub_pos, sub_neg, sub_eq_zero]

/-- Concrete counterexamples within the synthetic component ranges of
Appendix A, even at one fixed positive observation CV. -/
theorem synthetic_scores_do_not_determine_each_other :
    (∃ r₁ a₁ b₁ r₂ a₂ b₂ : ℝ,
      kgeComponents r₁ a₁ b₁ = kgeComponents r₂ a₂ b₂ ∧
      appendixNse r₁ a₁ b₁ (1 / 2) ≠ appendixNse r₂ a₂ b₂ (1 / 2)) ∧
    (∃ r₁ a₁ b₁ r₂ a₂ b₂ : ℝ,
      appendixNse r₁ a₁ b₁ (1 / 2) = appendixNse r₂ a₂ b₂ (1 / 2) ∧
      kgeComponents r₁ a₁ b₁ ≠ kgeComponents r₂ a₂ b₂) := by
  constructor
  · refine ⟨1, 1, 3 / 2, 1, 1 / 2, 1, ?_, ?_⟩ <;>
      norm_num [kgeComponents, appendixNse]
  · refine ⟨1, 1, 5 / 4, 1, 1 / 2, 1, ?_, ?_⟩
    · norm_num [appendixNse]
    · norm_num [kgeComponents]

/-- Compose the sum-of-squares definition, Appendix A and the mean-flow
benchmark for a common verification record. -/
theorem paired_record_theory [Nonempty Index] (simulation observation : Index → ℝ)
    (hvarianceSimulation : 0 < variance simulation)
    (hvarianceObservation : 0 < variance observation) (hmean : mean observation ≠ 0) :
    let meanFlow : Index → ℝ := fun _ => mean observation
    nse simulation observation =
        1 - (∑ i, (simulation i - observation i)^2) /
          (∑ i, (observation i - mean observation)^2) ∧
      nse simulation observation =
        appendixNse (pearson simulation observation)
          (standardDeviation simulation / standardDeviation observation)
          (mean simulation / mean observation)
          (standardDeviation observation / mean observation) ∧
      nse meanFlow observation = 0 ∧ pairedKge meanFlow observation = none ∧
      kgeComponents 0 (standardDeviation meanFlow / standardDeviation observation)
        (mean meanFlow / mean observation) = 1 - Real.sqrt 2 :=
  ⟨nse_eq_printed_sum_ratio simulation observation,
    appendix_a_from_paired_flows simulation observation
      hvarianceSimulation hvarianceObservation hmean,
    mean_flow_benchmarks observation hvarianceObservation hmean⟩

#print axioms paired_record_theory
#print axioms nse_eq_printed_sum_ratio
#print axioms appendix_a_from_paired_flows
#print axioms mean_flow_benchmarks
#print axioms skill_score_comparisons
#print axioms synthetic_scores_do_not_determine_each_other

end GeoLean.Hydrology.Knoben2019Efficiency

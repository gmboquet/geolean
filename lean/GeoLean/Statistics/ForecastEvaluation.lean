import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Forecast preprocessing, pooled observations, and regression scores -/

namespace GeoLean.Statistics.ProductionForecastConstraints

/-- Normalize the first of two observations using the population mean and
    variance computed from both records. -/
noncomputable def fullTraceFirstZScore (past future : ℝ) : ℝ :=
  let mean := (past + future) / 2
  (past - mean) / Real.sqrt (((past - mean)^2 + (future - mean)^2) / 2)

/-- A changed future observation can change a standardized input available
    at forecast issue time even with an identical observed prefix. This
    applies to Eq. (9) when the scaler is fitted before the temporal split. -/
theorem full_trace_zscore_uses_future (past difference : ℝ) (positive : 0 < difference) :
    fullTraceFirstZScore past (past + difference) = -1 ∧
      fullTraceFirstZScore past (past - difference) = 1 := by
  have scaled (future : ℝ) :
      fullTraceFirstZScore past future =
        -((future - past) / 2) / |(future - past) / 2| := by
    have center : past - (past + future) / 2 = -((future - past) / 2) := by ring
    have variance :
        ((past - (past + future) / 2)^2 + (future - (past + future) / 2)^2) / 2 =
          ((future - past) / 2)^2 := by ring
    dsimp only [fullTraceFirstZScore]
    rw [variance, Real.sqrt_sq_eq_abs, center]
  have halfPositive : 0 < difference / 2 := by positivity
  have above : (past + difference - past) / 2 = difference / 2 := by ring
  have below : (past - difference - past) / 2 = -(difference / 2) := by ring
  constructor
  · rw [scaled, above, abs_of_pos halfPositive, neg_div, div_self halfPositive.ne']
  · rw [scaled, below, neg_neg, abs_neg, abs_of_pos halfPositive, div_self halfPositive.ne']

#print axioms full_trace_zscore_uses_future

end GeoLean.Statistics.ProductionForecastConstraints

namespace GeoLean.Statistics.XiaoLearningChecks

/-- Centered cross-product over four paired well records. -/
def pooledCrossProduct (gas water : Fin 4 → ℚ) : ℚ :=
  (∑ i, gas i * water i) - (∑ i, gas i) * (∑ i, water i) / 4

/-- A source-specific control for the Marcellus analysis at different
spatial supports. Two groups individually show increasing gas and water,
while their pooled centered cross-product is negative. -/
theorem pooling_can_reverse_gas_water_trend :
    ∃ gas water : Fin 4 → ℚ,
      gas 0 < gas 1 ∧ water 0 < water 1 ∧
      gas 2 < gas 3 ∧ water 2 < water 3 ∧ pooledCrossProduct gas water < 0 := by
  refine ⟨![1, 2, 8, 9], ![8, 9, 1, 2], ?_⟩
  norm_num [pooledCrossProduct, Fin.sum_univ_succ] <;> decide

/-- IMAGE 2023 sequence-learning paper, Table 3, original DCA baseline
and ablations without static and dynamic covariates. -/
theorem conference_psl_table3_ranking :
    (0.902 : ℚ) < 1.856 ∧ 0.902 < (1.067 : ℚ) ∧ 0.902 < (1.219 : ℚ) ∧
    (0.609 : ℚ) < 0.809 ∧ 0.773 < (0.809 : ℚ) ∧ 0.740 < (0.809 : ℚ) := by
  norm_num

/-- IMAGE 2024 Weirong paper, Table 2. XGBoost has the lowest printed
MSE and highest printed R² among the compared tree ensembles. -/
theorem weirong_table2_ranking :
    (0.039 : ℚ) < 0.052 ∧ 0.039 < (0.048 : ℚ) ∧
    (0.095 : ℚ) < 0.318 ∧ 0.159 < (0.318 : ℚ) := by
  norm_num

end GeoLean.Statistics.XiaoLearningChecks

namespace GeoLean.Statistics.XiaoLearningDerivations

/-- In both IMAGE studies, the definitions preceding Table 3 imply a fixed
target variance for all models on a common pooled test vector. SSE and SST
are the unweighted sums on that vector; n is its length. -/
theorem pooled_mse_rsq_identity {n sst sse : ℝ} (nPos : 0 < n) (sstPos : 0 < sst) :
    sse / n = (1 - (1 - sse / sst)) * (sst / n) := by
  field_simp [nPos.ne', sstPos.ne']
  ring

/-- Under rounding to the nearest .001, the DCA and no-dynamic rows
of Table 3 of both IMAGE papers cannot share a pooled target variance. -/
theorem weirong_table3_incompatible_pooled_scores
    {variance dcaMSE dcaR noDynMSE noDynR : ℝ} (varianceNonneg : 0 ≤ variance)
    (dcaM : 1.8555 ≤ dcaMSE) (dcaRLower : 0.6085 ≤ dcaR)
    (noDynM : noDynMSE ≤ 1.2195) (noDynRUpper : noDynR ≤ 0.7405)
    (pooledDca : dcaMSE = (1 - dcaR) * variance)
    (pooledNoDyn : noDynMSE = (1 - noDynR) * variance) : False := by
  have lower := mul_le_mul_of_nonneg_right dcaRLower varianceNonneg
  have upper := mul_le_mul_of_nonneg_right noDynRUpper varianceNonneg
  linarith

/-- Starting from a target vector and two prediction vectors, the very same
sample count and centered total sum of squares enter both printed formulas.
The interval contradiction rules out even the indicated one-sided rounding
bounds when the target has positive variance. -/
theorem weirong_no_common_roster {Case : Type*} [Fintype Case] [Nonempty Case]
    (target baseline ablation : Case → ℝ) :
    let n := (Fintype.card Case : ℝ)
    let mean := (∑ i, target i) / n
    let sst := ∑ i, (target i - mean)^2
    let sse := fun forecast : Case → ℝ => ∑ i, (target i - forecast i)^2
    0 < sst → 1.8555 ≤ sse baseline / n → 0.6085 ≤ 1 - sse baseline / sst →
    sse ablation / n ≤ 1.2195 → 1 - sse ablation / sst ≤ 0.7405 → False := by
  dsimp only
  intro positive dcaM dcaR noDynM noDynR
  have count : 0 < (Fintype.card Case : ℝ) := by exact_mod_cast Fintype.card_pos
  exact weirong_table3_incompatible_pooled_scores (div_pos positive count).le
    dcaM dcaR noDynM noDynR (pooled_mse_rsq_identity count positive)
    (pooled_mse_rsq_identity count positive)

#print axioms pooled_mse_rsq_identity
#print axioms weirong_table3_incompatible_pooled_scores
#print axioms weirong_no_common_roster

end GeoLean.Statistics.XiaoLearningDerivations

namespace GeoLean.Statistics.ForecastEvaluation

/-- Paired absolute errors at the same observation. Perturbing a meter
reading by at most radius changes the error difference by at most twice
that radius. This is conditional on fixed forecasts and fixed support. -/
theorem paired_absolute_error_stability (forecast baseline measured actual radius : ℝ)
    (meter : |measured - actual| ≤ radius) :
    |(|forecast - measured| - |baseline - measured|) -
      (|forecast - actual| - |baseline - actual|)| ≤ 2 * radius := by
  have bound (q : ℝ) : abs (|q - measured| - |q - actual|) ≤ radius := by
    apply (abs_abs_sub_abs_le _ _).trans
    rw [show q - measured - (q - actual) = -(measured - actual) by ring, abs_neg]
    exact meter
  rcases abs_le.mp (bound forecast) with ⟨hl, hu⟩
  rcases abs_le.mp (bound baseline) with ⟨bl, bu⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end GeoLean.Statistics.ForecastEvaluation

namespace GeoLean.Statistics.ForecastEvaluation

/-- Appendix B. A reference center chosen from the printed axes can only
increase the denominator used to bound the usual pooled R² from above. -/
theorem centered_scatter_le {I : Type*} [Fintype I] (x : I → ℚ) (mean c : ℚ)
    (centered : ∑ i, (x i - mean) = 0) :
    ∑ i, (x i - mean)^2 ≤ ∑ i, (x i - c)^2 := by
  have h : ∀ i, (x i - c)^2 =
      (x i - mean)^2 + (2 * (mean - c)) * (x i - mean) + (mean - c)^2 := by
    intro i; ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, centered, mul_zero, add_zero]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- One lower bound on absolute residual and one upper bound on distance
to c for each well. Use zero and the entire frame for unresolved wells. -/
theorem plotted_pooled_ceiling {I : Type*} [Fintype I]
    (x y lower radius : I → ℚ) (mean c : ℚ)
    (centered : ∑ i, (x i - mean) = 0)
    (positive : 0 < ∑ i, (x i - mean)^2)
    (residual : ∀ i, 0 ≤ lower i ∧ lower i ≤ |y i - x i|)
    (within : ∀ i, |x i - c| ≤ radius i) :
    1 - (∑ i, (y i - x i)^2) / (∑ i, (x i - mean)^2) ≤
    1 - (∑ i, (lower i)^2) / (∑ i, (radius i)^2) := by
  have bound : ∑ i, (x i - mean)^2 ≤ ∑ i, (radius i)^2 := by
    apply (centered_scatter_le x mean c centered).trans
    refine Finset.sum_le_sum fun i _ => ?_
    simpa using pow_le_pow_left₀ (abs_nonneg _) (within i) 2
  have error : ∑ i, (lower i)^2 ≤ ∑ i, (y i - x i)^2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    simpa using pow_le_pow_left₀ (residual i).1 (residual i).2 2
  apply sub_le_sub_left
  exact (div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    positive bound).trans (div_le_div_of_nonneg_right error positive.le)

/-- A selected pair of dark pixels separated by more than one marker
diameter in a single coordinate cannot represent the same well marker. -/
theorem different_markers {x y center radius : ℚ}
    (first : |x - center| ≤ radius) (second : |y - center| ≤ radius) :
    |x - y| ≤ 2 * radius := by
  rcases abs_le.mp first with ⟨_, _⟩
  rcases abs_le.mp second with ⟨_, _⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For nonnegative volume measurements clipping a negative forecast
changes absolute loss by exactly the magnitude of the negative part. -/
theorem nonnegative_projection (p y : ℝ) (observed : 0 ≤ y) :
    |p - y| - |max p 0 - y| = max (-p) 0 ∧ (max p 0 - y)^2 ≤ (p - y)^2 := by
  rcases le_total 0 p with h | h
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h),
      abs_of_nonpos (by linarith : p - y ≤ 0), abs_of_nonpos (by linarith : (0 : ℝ) - y ≤ 0)]
    exact ⟨by ring, by nlinarith [mul_nonpos_of_nonpos_of_nonneg h observed]⟩

/-- The paired loss increases with the reading when the model forecast
is below the comparator. Reversing their roles reverses the ordering.
This gives the exact adverse endpoint for each fixed pair of forecasts. -/
theorem paired_loss_order {p b x y : ℚ} (models : p ≤ b) (readings : x ≤ y) :
    |p-x| - |b-x| ≤ |p-y| - |b-y| := by
  rw [abs_eq_max_neg, abs_eq_max_neg, abs_eq_max_neg, abs_eq_max_neg]
  simp only [max_def]
  split_ifs <;> linarith

/-- For a fixed decline curve shape, the normal equation yields the
global least-squares amplitude, including on a nonnegative feasible set
when the fitted amplitude is nonnegative. -/
theorem decline_fit {I : Type*} [Fintype I] (shape history : I → ℝ)
    (a b : ℝ) (normal : ∑ i, shape i * (a * shape i - history i) = 0) :
    (∑ i, (b * shape i - history i)^2) - (∑ i, (a * shape i - history i)^2) =
    (b - a)^2 * (∑ i, (shape i)^2) := by
  have h (i : I) : (b * shape i - history i)^2 - (a * shape i - history i)^2 =
      (b - a)^2 * (shape i)^2 + 2*(b-a)*(shape i * (a*shape i - history i)) := by ring
  rw [← Finset.sum_sub_distrib]
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, normal, mul_zero, add_zero]

end GeoLean.Statistics.ForecastEvaluation

/-! # Two unpictured Weirong test wells in IMAGE 2023 and 2024

Table 3 cannot be a common pooled score under ordinary rounding. Here we
test the alternative of averaging the four per-well scores equally.
The identities of the wells and the true aggregation remain unknown.
-/

namespace GeoLean.Statistics.ForecastEvaluation.Weirong

/-- Table 3 and Figures 3–4 give one-sided bounds on the mean and
the first two wells. Each displayed number permits half a last place.
The remaining two wells together favor DCA on MSE and PSL on R². -/
theorem hidden_totals
    {d₁ d₂ d₃ d₄ p₁ p₂ p₃ p₄ u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄ : ℝ}
    (dcaM : (d₁ + d₂ + d₃ + d₄) / 4 ≤ 1.8565)
    (pslM : 0.9015 ≤ (p₁ + p₂ + p₃ + p₄) / 4)
    (s₁d : 4.4775 ≤ d₁) (s₂d : 1.6815 ≤ d₂)
    (s₁p : p₁ ≤ 1.1635) (s₂p : p₂ ≤ 1.0505)
    (dcaR : (u₁ + u₂ + u₃ + u₄) / 4 ≤ 0.6095)
    (pslR : 0.8085 ≤ (v₁ + v₂ + v₃ + v₄) / 4)
    (s₁u : 0.5555 ≤ u₁) (s₂u : 0.6175 ≤ u₂)
    (s₁v : v₁ ≤ 0.8855) (s₂v : v₂ ≤ 0.7615) :
    0.125 ≤ (p₃ - d₃) + (p₄ - d₄) ∧
    0.322 ≤ (v₃ - u₃) + (v₄ - u₄) := by
  constructor
  · linarith only [dcaM, pslM, s₁d, s₂d, s₁p, s₂p]
  · linarith only [dcaR, pslR, s₁u, s₂u, s₁v, s₂v]

/-- Common positive target variance within each well links MSE to R².
Under the two residual bounds one well must favor DCA by more than
0.125 MSE and the other must favor PSL by more than 0.322 R². -/
theorem opposite_winners
    {d₃ d₄ p₃ p₄ u₃ u₄ v₃ v₄ s₃ s₄ : ℝ}
    (totals : 0.125 ≤ (p₃ - d₃) + (p₄ - d₄) ∧
              0.322 ≤ (v₃ - u₃) + (v₄ - u₄))
    (pos₃ : 0 < s₃) (pos₄ : 0 < s₄)
    (hd₃ : d₃ = (1 - u₃) * s₃) (hp₃ : p₃ = (1 - v₃) * s₃)
    (hd₄ : d₄ = (1 - u₄) * s₄) (hp₄ : p₄ = (1 - v₄) * s₄) :
    (0.125 < p₃ - d₃ ∧ 0.322 < v₄ - u₄) ∨
    (0.125 < p₄ - d₄ ∧ 0.322 < v₃ - u₃) := by
  obtain ⟨hm, hr⟩ := totals
  by_cases h : 0 < v₃ - u₃
  · right
    have a : p₃ < d₃ := by nlinarith only [hd₃, hp₃, mul_pos h pos₃]
    have b : 0.125 < p₄ - d₄ := by linarith
    refine ⟨b, ?_⟩
    by_contra! bad
    have h₄ : 0 ≤ v₄ - u₄ := by linarith
    nlinarith only [b, hd₄, hp₄, mul_nonneg h₄ pos₄.le]
  · left
    have h₄ : 0 < v₄ - u₄ := by linarith
    have a : p₄ < d₄ := by nlinarith only [hd₄, hp₄, mul_pos h₄ pos₄]
    have b : 0.125 < p₃ - d₃ := by linarith
    refine ⟨b, ?_⟩
    by_contra! bad
    have h₃ : 0 ≤ v₃ - u₃ := by linarith
    nlinarith only [b, hd₃, hp₃, mul_nonneg h₃ pos₃.le]

/-- One possible set of target variances for S1 through S4. Infer the two
unseen MSEs by solving for their sum and variance-normalized sum.
This is a consistency witness for the score cells alone. -/
def compatible (m₁ m₂ r₁ r₂ m r : ℚ) : Prop :=
  let s₁ : ℚ := 10.086
  let s₂ : ℚ := 4.401
  let s₃ : ℚ := 1
  let s₄ : ℚ := 4
  let t := 4 * m - m₁ - m₂
  let u := 4 * (1 - r) - m₁ / s₁ - m₂ / s₂
  let m₃ := (s₄ * u - t) * s₃ / (s₄ - s₃)
  let m₄ := t - m₃
  0 ≤ m₃ ∧ 0 ≤ m₄ ∧
  |1 - m₁ / s₁ - r₁| < 0.0005 ∧ |1 - m₂ / s₂ - r₂| < 0.0005 ∧
  (m₁ + m₂ + m₃ + m₄) / 4 = m ∧
  1 - (m₁ / s₁ + m₂ / s₂ + m₃ / s₃ + m₄ / s₄) / 4 = r

/-- DCA, no-static, no-dynamic and full PSL in figure order. -/
theorem equal_well_witness :
    compatible 4.478 1.682 0.556 0.618 1.856 0.609 ∧
    compatible 1.557 1.305 0.846 0.703 1.067 0.773 ∧
    compatible 1.587 1.318 0.843 0.701 1.219 0.740 ∧
    compatible 1.163 1.050 0.885 0.761 0.902 0.809 := by
  norm_num [compatible]

/-- At any negative forecast with magnitude at least ε, clipping to zero
reduces the squared gas-rate error by at least ε² for nonnegative truth. -/
theorem clip_loss_gain {truth forecast ε : ℝ} (ht : 0 ≤ truth)
    (he : 0 ≤ ε) (hf : forecast ≤ -ε) :
    ε ^ 2 ≤ (forecast - truth) ^ 2 - (max forecast 0 - truth) ^ 2 := by
  have h : forecast ≤ 0 := by linarith
  rw [max_eq_right h]
  nlinarith [mul_nonneg (show 0 ≤ -forecast - ε by linarith)
      (show 0 ≤ -forecast + ε by linarith), mul_nonpos_of_nonpos_of_nonneg h ht]

end GeoLean.Statistics.ForecastEvaluation.Weirong

namespace GeoLean.Statistics.ForecastEvaluation

export GeoLean.Statistics.XiaoLearningChecks
  (pooledCrossProduct)
alias pooling_can_reverse_gas_water_trend :=
  GeoLean.Statistics.XiaoLearningChecks.pooling_can_reverse_gas_water_trend
alias conference_psl_table3_ranking :=
  GeoLean.Statistics.XiaoLearningChecks.conference_psl_table3_ranking
alias weirong_table2_ranking :=
  GeoLean.Statistics.XiaoLearningChecks.weirong_table2_ranking

alias pooled_mse_rsq_identity :=
  GeoLean.Statistics.XiaoLearningDerivations.pooled_mse_rsq_identity
alias weirong_table3_incompatible_pooled_scores :=
  GeoLean.Statistics.XiaoLearningDerivations.weirong_table3_incompatible_pooled_scores
alias weirong_no_common_roster :=
  GeoLean.Statistics.XiaoLearningDerivations.weirong_no_common_roster

end GeoLean.Statistics.ForecastEvaluation

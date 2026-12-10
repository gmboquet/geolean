import GeoLean.Statistics.AbsoluteErrorAllocation
import GeoLean.Statistics.PairedLeastSquares

/-!
# Robeson and Willmott's decomposition of mean absolute error

PLOS ONE 18(2), e0279774, DOI 10.1371/journal.pone.0279774. Eqs. (1)–(17)
use equally weighted, paired scalar predictions and observations. The
fitted values are an intercept-bearing OLS fit of prediction on observation.
The zero-denominator convention follows the text on physical p. 6:
omit the zero contribution, retaining the original sample size.
-/

namespace GeoLean.Hydrology.RobesonWillmott2023MAE

open GeoLean.Statistics.ForecastEfficiency (mean mse)
open GeoLean.Statistics.PairedLeastSquares
open GeoLean.Statistics.AbsoluteErrorAllocation
open scoped BigOperators

variable {Index : Type*} [Fintype Index]

noncomputable def mae (obs pred : Index → ℝ) : ℝ := mean (fun i => |pred i - obs i|)

noncomputable def rmse (obs pred : Index → ℝ) : ℝ := Real.sqrt (mse pred obs)

/-- Eq. (7). Its sign distinguishes mean overprediction and underprediction. -/
noncomputable def bias (obs pred : Index → ℝ) : ℝ := mean pred - mean obs

/-- Eq. (8). -/
noncomputable def unbiased (obs pred : Index → ℝ) (i : Index) : ℝ := pred i - bias obs pred

/-- Eq. (10). -/
noncomputable def unbiasedFit (obs pred : Index → ℝ) (i : Index) : ℝ :=
  fitted obs pred i - bias obs pred

/-- Signed bias, proportionality and unsystematic errors. Their magnitudes
are the source's b, pᵢ and uᵢ in Eqs. (9), (11) and (13). -/
noncomputable def signed (obs pred : Index → ℝ) (i : Index) : Fin 3 → ℝ :=
  ![bias obs pred, unbiasedFit obs pred i - obs i, pred i - fitted obs pred i]

/-- The per-pair contributions to Eqs. (14)–(16). -/
noncomputable def contribution (obs pred : Index → ℝ) (i : Index) (j : Fin 3) : ℝ :=
  attributed (signed obs pred i) j

noncomputable def component (obs pred : Index → ℝ) (j : Fin 3) : ℝ :=
  mean (fun i => contribution obs pred i j)

theorem metric_formulas (obs pred : Index → ℝ) :
    mse pred obs = (∑ i, (pred i - obs i) ^ 2) / (Fintype.card Index : ℝ) ∧
    rmse obs pred = Real.sqrt ((∑ i, (pred i - obs i) ^ 2) / (Fintype.card Index : ℝ)) ∧
    mae obs pred = (∑ i, |pred i - obs i|) / (Fintype.card Index : ℝ) := by
  simp [mse, rmse, mae, mean, Fintype.expect_eq_sum_div_card]

theorem unbiased_mean [Nonempty Index] (obs pred : Index → ℝ) :
    mean (unbiased obs pred) = mean obs := by
  unfold unbiased
  rw [mean_sub_constant]
  unfold bias
  ring

theorem unbiased_fit_agrees_with_refit [Nonempty Index] (obs pred : Index → ℝ) (i : Index) :
    unbiasedFit obs pred i = fitted obs (unbiased obs pred) i := by
  symm
  exact fitted_sub_constant obs pred (bias obs pred) i

theorem proportional_deviation (obs pred : Index → ℝ) (i : Index) :
    unbiasedFit obs pred i - obs i = (gradient obs pred - 1) * centered obs i := by
  unfold unbiasedFit fitted bias centered
  ring

theorem unsystematic_deviation (obs pred : Index → ℝ) (i : Index) :
    unbiased obs pred i - unbiasedFit obs pred i = pred i - fitted obs pred i := by
  unfold unbiased unbiasedFit
  ring

theorem signed_sum (obs pred : Index → ℝ) (i : Index) :
    (∑ j, signed obs pred i j) = pred i - obs i := by
  simp [Fin.sum_univ_three, signed, unbiasedFit]
  ring

theorem zero_denominator_iff (obs pred : Index → ℝ) (i : Index) :
    mass (signed obs pred i) = 0 ↔
      bias obs pred = 0 ∧ pred i = obs i ∧ fitted obs pred i = obs i := by
  rw [mass_eq_zero_iff]
  constructor
  · intro h
    have hb : bias obs pred = 0 := h 0
    have hp : unbiasedFit obs pred i - obs i = 0 := h 1
    have hu : pred i - fitted obs pred i = 0 := h 2
    have hf : fitted obs pred i = obs i := by
      unfold unbiasedFit at hp
      linarith
    exact ⟨hb, (sub_eq_zero.mp hu).trans hf, hf⟩
  · rintro ⟨hb, hp, hf⟩ j
    fin_cases j <;> simp [signed, hb, hp, hf, unbiasedFit]

theorem contribution_formula (obs pred : Index → ℝ) (i : Index) (j : Fin 3) :
    contribution obs pred i j =
      |signed obs pred i j| / mass (signed obs pred i) * |pred i - obs i| := by
  unfold contribution attributed
  rw [signed_sum]
  ring

theorem exact_pair_contributes_zero (obs pred : Index → ℝ) (i : Index)
    (h : pred i = obs i) (j : Fin 3) : contribution obs pred i j = 0 := by
  rw [contribution_formula, h, sub_self, abs_zero, mul_zero]

theorem component_nonneg (obs pred : Index → ℝ) (j : Fin 3) :
    0 ≤ component obs pred j := by
  unfold component mean
  rw [Fintype.expect_eq_sum_div_card]
  exact div_nonneg (Finset.sum_nonneg fun i _ => attributed_nonneg _ _) (by positivity)

theorem bias_component_le_abs_bias [Nonempty Index] (obs pred : Index → ℝ) :
    component obs pred 0 ≤ |bias obs pred| := by
  have h : ∀ i, contribution obs pred i 0 ≤ |bias obs pred| :=
    fun i => attributed_le_magnitude (signed obs pred i) 0
  unfold component mean
  rw [← Fintype.expect_const (ι := Index) |bias obs pred|, Fintype.expect_eq_sum_div_card,
    Fintype.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)

/-- Eq. (17), including the text's zero-contribution convention. -/
theorem mae_partition (obs pred : Index → ℝ) :
    mae obs pred = component obs pred 0 + component obs pred 1 + component obs pred 2 := by
  have h (i : Index) :
      contribution obs pred i 0 + contribution obs pred i 1 + contribution obs pred i 2 =
        |pred i - obs i| := by
    have hsum := attributed_sum (signed obs pred i)
    rw [signed_sum, Fin.sum_univ_three] at hsum
    simpa only [add_assoc, contribution] using hsum
  unfold mae component mean
  rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
  exact Finset.expect_congr rfl fun i _ => (h i).symm

theorem error_shares_sum_one (obs pred : Index → ℝ) (h : mae obs pred ≠ 0) :
    component obs pred 0 / mae obs pred + component obs pred 1 / mae obs pred +
      component obs pred 2 / mae obs pred = 1 := by
  rw [← add_div, ← add_div, ← mae_partition, div_self h]

/-- The proportionality component changes sign across the observed mean
as dictated by the slope departure from one. -/
theorem proportionality_sign (obs pred : Index → ℝ) (i : Index) :
    (gradient obs pred < 1 → obs i < mean obs → obs i < unbiasedFit obs pred i) ∧
    (gradient obs pred < 1 → mean obs < obs i → unbiasedFit obs pred i < obs i) ∧
    (1 < gradient obs pred → obs i < mean obs → unbiasedFit obs pred i < obs i) ∧
    (1 < gradient obs pred → mean obs < obs i → obs i < unbiasedFit obs pred i) := by
  have h := proportional_deviation obs pred i
  unfold centered at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hgrad hobs
    have := mul_pos_of_neg_of_neg (sub_neg.mpr hgrad) (sub_neg.mpr hobs)
    linarith only [h, this]
  · intro hgrad hobs
    have := mul_neg_of_neg_of_pos (sub_neg.mpr hgrad) (sub_pos.mpr hobs)
    linarith only [h, this]
  · intro hgrad hobs
    have := mul_neg_of_pos_of_neg (sub_pos.mpr hgrad) (sub_neg.mpr hobs)
    linarith only [h, this]
  · intro hgrad hobs
    have := mul_pos (sub_pos.mpr hgrad) (sub_pos.mpr hobs)
    linarith only [h, this]

/-- The source's paired-data theory. A prediction and reference are
provided for each row in a nonempty record. Observations treated as
reliable inputs in the paper, rather than a stochastic error model,
are the reference values here. -/
structure Theory (obs pred : Index → ℝ) : Prop where
  metrics :
    mse pred obs = (∑ i, (pred i - obs i) ^ 2) / (Fintype.card Index : ℝ) ∧
    rmse obs pred = Real.sqrt ((∑ i, (pred i - obs i) ^ 2) / (Fintype.card Index : ℝ)) ∧
    mae obs pred = (∑ i, |pred i - obs i|) / (Fintype.card Index : ℝ)
  ols : ∀ intercept gradient', (∑ i, (pred i - fitted obs pred i) ^ 2) ≤
      ∑ i, (pred i - (intercept + gradient' * obs i)) ^ 2
  mseAdditive : mse pred obs = mse (fitted obs pred) obs + mse pred (fitted obs pred)
  zeroBias : mean (unbiased obs pred) = mean obs
  refit : ∀ i, unbiasedFit obs pred i = fitted obs (unbiased obs pred) i
  slopeInvariant : gradient obs (unbiased obs pred) = gradient obs pred
  proportional : ∀ i, unbiasedFit obs pred i - obs i =
      (gradient obs pred - 1) * centered obs i
  slopeSigns : ∀ i,
    (gradient obs pred < 1 → obs i < mean obs → obs i < unbiasedFit obs pred i) ∧
    (gradient obs pred < 1 → mean obs < obs i → unbiasedFit obs pred i < obs i) ∧
    (1 < gradient obs pred → obs i < mean obs → unbiasedFit obs pred i < obs i) ∧
    (1 < gradient obs pred → mean obs < obs i → obs i < unbiasedFit obs pred i)
  unsystematic : ∀ i, unbiased obs pred i - unbiasedFit obs pred i = pred i - fitted obs pred i
  zeroWeight : ∀ i, mass (signed obs pred i) = 0 ↔
    bias obs pred = 0 ∧ pred i = obs i ∧ fitted obs pred i = obs i
  weights : ∀ i j, contribution obs pred i j =
    |signed obs pred i j| / mass (signed obs pred i) * |pred i - obs i|
  exactPoints : ∀ i, pred i = obs i → ∀ j, contribution obs pred i j = 0
  nonnegative : ∀ j, 0 ≤ component obs pred j
  biasBound : component obs pred 0 ≤ |bias obs pred|
  maeAdditive : mae obs pred = component obs pred 0 + component obs pred 1 + component obs pred 2
  shares : mae obs pred ≠ 0 →
    component obs pred 0 / mae obs pred + component obs pred 1 / mae obs pred +
      component obs pred 2 / mae obs pred = 1

theorem paper_theory [Nonempty Index] (obs pred : Index → ℝ) : Theory obs pred where
  metrics := metric_formulas obs pred
  ols := minimizes_squared_loss obs pred
  mseAdditive := squared_error_partition obs pred
  zeroBias := unbiased_mean obs pred
  refit := unbiased_fit_agrees_with_refit obs pred
  slopeInvariant := gradient_sub_constant obs pred (bias obs pred)
  proportional := proportional_deviation obs pred
  slopeSigns := proportionality_sign obs pred
  unsystematic := unsystematic_deviation obs pred
  zeroWeight := zero_denominator_iff obs pred
  weights := contribution_formula obs pred
  exactPoints := exact_pair_contributes_zero obs pred
  nonnegative := component_nonneg obs pred
  biasBound := bias_component_le_abs_bias obs pred
  maeAdditive := mae_partition obs pred
  shares := error_shares_sum_one obs pred

#print axioms metric_formulas
#print axioms unbiased_mean
#print axioms unbiased_fit_agrees_with_refit
#print axioms proportional_deviation
#print axioms unsystematic_deviation
#print axioms signed_sum
#print axioms zero_denominator_iff
#print axioms contribution_formula
#print axioms exact_pair_contributes_zero
#print axioms component_nonneg
#print axioms bias_component_le_abs_bias
#print axioms mae_partition
#print axioms error_shares_sum_one
#print axioms proportionality_sign
#print axioms paper_theory

end GeoLean.Hydrology.RobesonWillmott2023MAE

import GeoLean.Hydrology.RobesonWillmott2023MAE
import GeoLean.Statistics.FiniteErrorMagnitude

/-!
# Willmott and Matsuura (2005), paired-error magnitudes

Eqs. (1)–(4) use `prediction - observation` on a nonempty paired record.
The variance comparison holds at fixed MAE. The sharp upper envelope
and the score of any particular record are different mathematical claims.
-/

namespace GeoLean.Hydrology.WillmottMatsuura2005Errors

open GeoLean.Statistics.ForecastEfficiency (mean mse variance)
open GeoLean.Statistics.FiniteErrorMagnitude
open GeoLean.Statistics.FiniteRMSE (rms)
open GeoLean.Hydrology.RobesonWillmott2023MAE (rmse mae bias metric_formulas)
open scoped BigOperators

noncomputable section

variable {Index : Type*} [Fintype Index]

/-- Eq. (1), with a positive total weight and power at least one in the source. -/
def powerError (weight residual : Index → ℝ) (power : ℝ) : ℝ :=
  (weightedAverage weight (fun i => |residual i| ^ power)) ^ (1 / power)

theorem equations_one_to_four (obs pred : Index → ℝ) :
    let e := fun i => pred i - obs i
    powerError (fun _ => 1) e 1 = mae obs pred ∧
    powerError (fun _ => 1) e 2 = rmse obs pred ∧
    rmse obs pred = Real.sqrt ((∑ i, (e i) ^ 2) / (Fintype.card Index : ℝ)) ∧
    mae obs pred = (∑ i, |e i|) / (Fintype.card Index : ℝ) ∧
    mean e = bias obs pred := by
  obtain ⟨_, h₂, h₃⟩ := metric_formulas obs pred
  refine ⟨?_, ?_, h₂, h₃, ?_⟩
  · rw [h₃]
    simp [powerError, weightedAverage]
  · rw [h₂, Real.sqrt_eq_rpow]
    simp [powerError, weightedAverage, sq_abs]
  · exact Finset.expect_sub_distrib _ _ _

theorem paired_bounds [Nonempty Index] (obs pred : Index → ℝ) :
    |bias obs pred| ≤ mae obs pred ∧ mae obs pred ≤ rmse obs pred ∧
      rmse obs pred ≤ Real.sqrt (Fintype.card Index : ℝ) * mae obs pred := by
  let e := fun i => pred i - obs i
  rw [← (equations_one_to_four obs pred).2.2.2.2]
  exact ⟨abs_mean_le_meanMagnitude e, meanMagnitude_le_rms e, rms_le_card_sqrt_mul_meanMagnitude e⟩

theorem paired_equality_regimes [Nonempty Index] (obs pred : Index → ℝ) :
    (rmse obs pred = mae obs pred ↔ ∀ i, |pred i - obs i| = mae obs pred) ∧
    (rmse obs pred = Real.sqrt (Fintype.card Index : ℝ) * mae obs pred ↔
      (Function.support fun i => pred i - obs i).Subsingleton) :=
  ⟨rms_eq_meanMagnitude_iff _, rms_eq_card_sqrt_mul_meanMagnitude_iff _⟩

/-- The paired, equal-weight score relationships in Eqs. (1)–(4) and §3. -/
theorem paired_error_theory [Nonempty Index] (obs pred : Index → ℝ) :
    let e := fun i => pred i - obs i
    let upper := Real.sqrt (Fintype.card Index : ℝ) * mae obs pred
    powerError (fun _ => 1) e 1 = mae obs pred ∧
    powerError (fun _ => 1) e 2 = rmse obs pred ∧
    |bias obs pred| ≤ mae obs pred ∧ mae obs pred ≤ rmse obs pred ∧ rmse obs pred ≤ upper ∧
    (rmse obs pred = mae obs pred ↔ ∀ i, |e i| = mae obs pred) ∧
    (rmse obs pred = upper ↔ (Function.support e).Subsingleton) ∧
    rmse obs pred ^ 2 = mae obs pred ^ 2 + variance (fun i => |e i|) := by
  obtain ⟨h₁, h₂, _⟩ := equations_one_to_four obs pred
  obtain ⟨hb, hl, hu⟩ := paired_bounds obs pred
  obtain ⟨hel, heu⟩ := paired_equality_regimes obs pred
  exact ⟨h₁, h₂, hb, hl, hu, hel, heu, rms_sq_eq_meanMagnitude_sq_add_variance _⟩

theorem concentration_increases_square_sum (small large shift : ℝ)
    (h₀ : 0 ≤ shift) (h₁ : shift ≤ small) (h₂ : small ≤ large) :
    0 ≤ small - shift ∧ (small - shift) + (large + shift) = small + large ∧
      small ^ 2 + large ^ 2 ≤ (small - shift) ^ 2 + (large + shift) ^ 2 := by
  refine ⟨sub_nonneg.mpr h₁, by ring, ?_⟩
  nlinarith only [sq_nonneg shift, mul_nonneg h₀ (sub_nonneg.mpr h₂)]

theorem rms_comparison_at_fixed_meanMagnitude {Other : Type*} [Fintype Other] [Nonempty Other]
    [Nonempty Index] (first : Index → ℝ) (second : Other → ℝ)
    (hm : meanMagnitude first = meanMagnitude second) :
    rms first < rms second ↔ variance (fun i => |first i|) < variance (fun i => |second i|) := by
  have h₁ := rms_sq_eq_meanMagnitude_sq_add_variance first
  have h₂ := rms_sq_eq_meanMagnitude_sq_add_variance second
  have h := sq_lt_sq₀ (Real.sqrt_nonneg (𝔼 i, (first i) ^ 2))
    (Real.sqrt_nonneg (𝔼 i, (second i) ^ 2))
  change rms first ^ 2 < rms second ^ 2 ↔ rms first < rms second at h
  rw [← h, h₁, h₂, hm, add_lt_add_iff_left]

/-- Changing the unit used for all areas or durations preserves the
weighted average in Eq. (1). -/
theorem powerError_weight_unit_invariant (weight residual : Index → ℝ) (power conversion : ℝ)
    (hc : 0 < conversion) :
    powerError (fun i => conversion * weight i) residual power = powerError weight residual power := by
  unfold powerError
  rw [weightedAverage_rescale _ _ hc.ne']

def exampleMagnitudes : Fin 5 → Fin 4 → ℝ :=
  ![![2, 2, 2, 2], ![1, 1, 3, 3], ![1, 1, 1, 5], ![0, 0, 1, 7], ![0, 0, 0, 8]]

theorem table_one (case : Fin 5) :
    (∑ i, |exampleMagnitudes case i|) = 8 ∧ meanMagnitude (exampleMagnitudes case) = 2 ∧
    (∑ i, (exampleMagnitudes case i) ^ 2) = (![16, 20, 28, 50, 64] : Fin 5 → ℝ) case ∧
    rms (exampleMagnitudes case) = Real.sqrt ((![4, 5, 7, 25 / 2, 16] : Fin 5 → ℝ) case) := by
  have ht : (∑ i, |exampleMagnitudes case i|) = 8 ∧
      (∑ i, (exampleMagnitudes case i) ^ 2) = (![16, 20, 28, 50, 64] : Fin 5 → ℝ) case := by
    fin_cases case <;> norm_num [exampleMagnitudes, Fin.sum_univ_succ]
  refine ⟨ht.1, ?_, ht.2, ?_⟩
  · rw [meanMagnitude, mean, Fintype.expect_eq_sum_div_card, ht.1]
    norm_num
  · rw [rms, Fintype.expect_eq_sum_div_card, ht.2]
    congr 1
    fin_cases case <;> norm_num

theorem table_one_variance (case : Fin 5) :
    variance (fun i => |exampleMagnitudes case i|) = (![0, 1, 3, 17 / 2, 12] : Fin 5 → ℝ) case := by
  have h := rms_sq_eq_meanMagnitude_sq_add_variance (exampleMagnitudes case)
  rw [(table_one case).2.1, (table_one case).2.2.2, Real.sq_sqrt (by fin_cases case <;> norm_num)] at h
  fin_cases case <;> norm_num at h ⊢ <;> linarith

theorem increasing_sample_size_can_decrease_rms_at_fixed_mean :
    ∃ a : Fin 2 → ℝ, ∃ b : Fin 3 → ℝ,
      meanMagnitude a = meanMagnitude b ∧ rms b < rms a := by
  refine ⟨![2, 0], fun _ => 1, ?_, ?_⟩
  · norm_num [meanMagnitude, mean, Fintype.expect_eq_sum_div_card, Fin.sum_univ_two, Fin.sum_univ_three]
  · have h : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    simpa [rms, Fintype.expect_eq_sum_div_card, Fin.sum_univ_two, Fin.sum_univ_three] using h

theorem same_rms_can_have_different_mean_magnitude :
    ∃ a b : Fin 4 → ℝ, rms a = rms b ∧ meanMagnitude a ≠ meanMagnitude b := by
  refine ⟨fun _ => 1, ![0, 0, 0, 2], ?_, ?_⟩ <;>
    norm_num [rms, meanMagnitude, mean, Fintype.expect_eq_sum_div_card, Fin.sum_univ_succ]

theorem squared_difference_triangle_failure :
    ¬ ((2 : ℝ) - 0) ^ 2 ≤ ((2 : ℝ) - 1) ^ 2 + ((1 : ℝ) - 0) ^ 2 := by norm_num

end

end GeoLean.Hydrology.WillmottMatsuura2005Errors

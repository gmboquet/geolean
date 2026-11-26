import Mathlib.Analysis.SpecialFunctions.Exp

/-! The OneStrata methods supplement, equations (20)–(23) and (51).

A window that covers the entire age grid is neutral in the published
likelihood. A live producer must separately establish that the window does
not affect any other input to the downstream inference. -/
namespace GeoLean.OneStrata.R01.WindowLikelihood

open scoped BigOperators

noncomputable def outsideDistance (younger older age : ℝ) : ℝ :=
  max (younger - age) 0 + max (age - older) 0

noncomputable def likelihood (younger older scale cap age : ℝ) : ℝ :=
  Real.exp (-min (outsideDistance younger older age / scale) cap)

theorem likelihood_eq_one_of_covered {younger older scale cap age : ℝ}
    (younger_le : younger ≤ age) (le_older : age ≤ older) (cap_nonneg : 0 ≤ cap) :
    likelihood younger older scale cap age = 1 := by
  simp [likelihood, outsideDistance, max_eq_right (sub_nonpos.mpr younger_le),
    max_eq_right (sub_nonpos.mpr le_older), min_eq_left cap_nonneg]

theorem likelihood_lt_one_of_outside {younger older scale cap age : ℝ}
    (outside : age < younger ∨ older < age) (scale_pos : 0 < scale) (cap_pos : 0 < cap) :
    likelihood younger older scale cap age < 1 := by
  apply Real.exp_lt_one_iff.mpr
  apply neg_lt_zero.mpr
  apply lt_min (div_pos ?_ scale_pos) cap_pos
  unfold outsideDistance
  rcases outside with younger_gt | older_lt
  · exact add_pos_of_pos_of_nonneg
      ((sub_pos.mpr younger_gt).trans_le (le_max_left _ _)) (le_max_right _ _)
  · exact add_pos_of_nonneg_of_pos (le_max_right _ _)
      ((sub_pos.mpr older_lt).trans_le (le_max_left _ _))

noncomputable def normalized {Grid : Type*} [Fintype Grid] (weight : Grid → ℝ) : Grid → ℝ :=
  fun k => weight k / ∑ j, weight j

/-- A window covering the nonzero support gives the same result as omission,
even when the original supplied weights need to be normalized. -/
theorem normalized_eq_of_window_covers_support {Grid : Type*} [Fintype Grid]
    (age fused : Grid → ℝ) {younger older scale cap : ℝ}
    (covered : ∀ k, fused k ≠ 0 → younger ≤ age k ∧ age k ≤ older)
    (cap_nonneg : 0 ≤ cap) :
    normalized (fun k => fused k * likelihood younger older scale cap (age k)) = normalized fused := by
  congr 1
  funext k
  by_cases nonzero : fused k ≠ 0
  · have support := covered k nonzero
    rw [likelihood_eq_one_of_covered support.1 support.2 cap_nonneg, mul_one]
  · simp [not_ne_iff.mp nonzero]

/-- Applying a covering window and normalizing preserves the fused distribution. -/
theorem occurrence_eq_of_grid_covered {Grid : Type*} [Fintype Grid]
    (age fused : Grid → ℝ) {younger older scale cap : ℝ}
    (covered : ∀ k, younger ≤ age k ∧ age k ≤ older) (cap_nonneg : 0 ≤ cap)
    (total : ∑ k, fused k = 1) :
    normalized (fun k => fused k * likelihood younger older scale cap (age k)) = fused := by
  rw [normalized_eq_of_window_covers_support age fused (fun k _ => covered k) cap_nonneg]
  funext k
  simp [normalized, total]

/-- Positive weight at an inside age fixes the normalization scale. Positive
weight at an outside age then prevents a clipped window from being neutral. -/
theorem normalized_ne_of_support_crosses_window {Grid : Type*} [Fintype Grid]
    (age fused : Grid → ℝ) {younger older scale cap : ℝ} (inside outside : Grid)
    (inside_covered : younger ≤ age inside ∧ age inside ≤ older)
    (outside_uncovered : age outside < younger ∨ older < age outside)
    (inside_mass : 0 < fused inside) (outside_mass : 0 < fused outside)
    (scale_pos : 0 < scale) (cap_pos : 0 < cap)
    (fused_total : (∑ k, fused k) ≠ 0)
    (weighted_total : (∑ k, fused k * likelihood younger older scale cap (age k)) ≠ 0) :
    normalized (fun k => fused k * likelihood younger older scale cap (age k)) ≠ normalized fused := by
  intro unchanged
  have inside_eq := congrFun unchanged inside
  simp only [normalized, likelihood_eq_one_of_covered inside_covered.1 inside_covered.2 cap_pos.le,
    mul_one] at inside_eq
  have totals_eq := (mul_left_cancel₀ (ne_of_gt inside_mass)
    ((div_eq_div_iff weighted_total fused_total).mp inside_eq)).symm
  have outside_eq := congrFun unchanged outside
  simp only [normalized] at outside_eq
  have cross := (div_eq_div_iff weighted_total fused_total).mp outside_eq
  rw [totals_eq] at cross
  have weight_eq := mul_right_cancel₀ fused_total cross
  exact (ne_of_lt (likelihood_lt_one_of_outside outside_uncovered scale_pos cap_pos))
    (mul_left_cancel₀ (ne_of_gt outside_mass) (weight_eq.trans (mul_one _).symm))

/-- The section groups occurrence likelihoods by horizon before path inference. -/
noncomputable def horizonWeights {Grid : Type*} (occurrences : List (Grid → ℝ)) : Grid → ℝ :=
  fun k => (occurrences.map (fun occurrence => occurrence k)).prod

/-- A covering target window leaves the complete grouped section unchanged.
The other occurrences, other horizons and downstream calculation are fixed. -/
theorem section_readout_eq_of_window_covers_support {Grid Output : Type*} [Fintype Grid]
    (age fused : Grid → ℝ) (beforeTarget afterTarget lower higher : List (Grid → ℝ))
    (readout : List (Grid → ℝ) → Output) {younger older scale cap : ℝ}
    (covered : ∀ k, fused k ≠ 0 → younger ≤ age k ∧ age k ≤ older) (cap_nonneg : 0 ≤ cap) :
    readout (lower ++
      horizonWeights (beforeTarget ++
        normalized (fun k => fused k * likelihood younger older scale cap (age k)) :: afterTarget) ::
      higher) =
    readout (lower ++ horizonWeights (beforeTarget ++ normalized fused :: afterTarget) :: higher) := by
  rw [normalized_eq_of_window_covers_support age fused covered cap_nonneg]

/-- A deterministic downstream calculation with all other inputs fixed sees the same
occurrence distribution. This applies to the published horizon and path calculation when
the window bounds and presence flag are absent from its other inputs. -/
theorem readout_eq_of_grid_covered {Grid Output : Type*} [Fintype Grid]
    (age fused : Grid → ℝ) (readout : (Grid → ℝ) → Output) {younger older scale cap : ℝ}
    (covered : ∀ k, younger ≤ age k ∧ age k ≤ older) (cap_nonneg : 0 ≤ cap)
    (total : ∑ k, fused k = 1) :
    readout (normalized (fun k => fused k * likelihood younger older scale cap (age k))) =
      readout fused :=
  congrArg readout (occurrence_eq_of_grid_covered age fused covered cap_nonneg total)

end GeoLean.OneStrata.R01.WindowLikelihood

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

/-- Applying a covering window and normalizing preserves the fused distribution. -/
theorem occurrence_eq_of_grid_covered {Grid : Type*} [Fintype Grid]
    (age fused : Grid → ℝ) {younger older scale cap : ℝ}
    (covered : ∀ k, younger ≤ age k ∧ age k ≤ older) (cap_nonneg : 0 ≤ cap)
    (total : ∑ k, fused k = 1) :
    normalized (fun k => fused k * likelihood younger older scale cap (age k)) = fused := by
  have weight_eq : (fun k => fused k * likelihood younger older scale cap (age k)) = fused := by
    funext k
    rw [likelihood_eq_one_of_covered (covered k).1 (covered k).2 cap_nonneg, mul_one]
  rw [weight_eq]
  funext k
  simp [normalized, total]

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

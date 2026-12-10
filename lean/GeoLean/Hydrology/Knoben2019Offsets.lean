import GeoLean.Hydrology.Knoben2019Efficiency
import GeoLean.Statistics.AffineForecastScores

/-!
# Knoben, Freer and Woods (2019), uniform discharge offsets

Section 3.1 and Figure 1 use forecasts formed by adding a constant in
mm/day to the observed discharge at every time. The absolute offset
is measured against the mean by KGE and against the standard deviation
by NSE. Observation and forecast use the same times and units.
-/

namespace GeoLean.Hydrology.Knoben2019Offsets

open GeoLean.Statistics.ForecastEfficiency GeoLean.Statistics.AffineForecastScores

variable {Index : Type*} [Fintype Index] [Nonempty Index]

/-- Exact scores of the paper's uniform-offset experiments. -/
theorem constant_offset_scores (observation : Index → ℝ) (offset : ℝ)
    (hvariance : 0 < variance observation) (hmean : mean observation ≠ 0) :
    nse (affine 1 offset observation) observation = 1 - offset^2 / variance observation ∧
      pairedKge (affine 1 offset observation) observation =
        some (1 - |offset / mean observation|) := by
  constructor
  · rw [nse, mse_affine]
    simp
  · rw [pairedKge_affine observation 1 offset zero_lt_one hvariance hmean]
    simp only [kgeComponents, sub_self, zero_pow (by decide : 2 ≠ 0),
      zero_add, add_sub_cancel_left, Real.sqrt_sq_eq_abs]

/-- The two thresholds in Section 3.1 measure the same offset against
different scales. The inequalities use the strict comparisons in the
paper's synthetic setup. -/
theorem constant_offset_thresholds (observation : Index → ℝ) (offset : ℝ)
    (hvariance : 0 < variance observation) (hmean : mean observation ≠ 0) :
    ((1 / 2 : ℝ) < nse (affine 1 offset observation) observation ↔
      offset^2 < variance observation / 2) ∧
    (∃ kge, pairedKge (affine 1 offset observation) observation = some kge ∧
      ((3 / 10 : ℝ) < kge ↔ |offset / mean observation| < 7 / 10)) := by
  obtain ⟨hNse, hKge⟩ := constant_offset_scores observation offset hvariance hmean
  constructor
  · rw [hNse]
    have h : (1 / 2 : ℝ) < 1 - offset^2 / variance observation ↔
        offset^2 / variance observation < 1 / 2 := by
      constructor <;> intro h <;> linarith
    rw [h, div_lt_iff₀ hvariance]
    constructor <;> intro h <;> linarith
  · refine ⟨1 - |offset / mean observation|, hKge, ?_⟩
    constructor <;> intro h <;> linarith

/-- With the cited scaling equation, changing only the variability weight
preserves KGE for Figure 1's uniform-offset forecast. -/
theorem variability_weight_preserves_offset_kge (observation : Index → ℝ)
    (offset variabilityScale : ℝ) (hvariance : 0 < variance observation)
    (hmean : mean observation ≠ 0) :
    pairedKge (affine 1 offset observation) observation =
      some (scaledKge 1 variabilityScale 1 1 1 (1 + offset / mean observation)) := by
  rw [(constant_offset_scores observation offset hvariance hmean).2,
    scaledKge_of_mean_bias_only]
  simp

/-- Even allowing nearest-hundredth rounding, the Figure 1g unweighted
score of 0.03 and the Section 3.4 scaled score of 0.81 cannot both
describe the same constant-offset forecast under the cited equation. -/
theorem figure_one_g_scaled_score_discrepancy (observation : Index → ℝ)
    (hvariance : 0 < variance observation) (hmean : mean observation ≠ 0)
    {unweighted : ℝ}
    (hscore : pairedKge (affine 1 (7 / 10) observation) observation = some unweighted)
    (hfigure : |unweighted - 3 / 100| ≤ 1 / 200) :
    ¬ |scaledKge 1 5 1 1 1 (1 + (7 / 10) / mean observation) - 81 / 100| ≤ 1 / 200 := by
  have hSame : unweighted = scaledKge 1 5 1 1 1 (1 + (7 / 10) / mean observation) := by
    rw [variability_weight_preserves_offset_kge observation (7 / 10) 5 hvariance hmean]
      at hscore
    exact (Option.some.inj hscore).symm
  rw [← hSame, abs_le] at *
  intro h
  linarith [hfigure.2, h.1]

#print axioms variability_weight_preserves_offset_kge
#print axioms figure_one_g_scaled_score_discrepancy
#print axioms constant_offset_scores
#print axioms constant_offset_thresholds

end GeoLean.Hydrology.Knoben2019Offsets

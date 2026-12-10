import GeoLean.Statistics.SeasonalBenchmark
import GeoLean.Statistics.AffineCalibrationSkill
import GeoLean.Statistics.PairedAffineInvariance

/-!
# Efficiency definitions compared by Melsen et al. (2025)

DOI 10.1080/02626667.2025.2475105, Sections 2 and 4.3 and the Appendix.
The Appendix's printed predictor and Aitken's cited regression use
opposite predictor-response assignments. Their scores are kept explicit.
-/

namespace GeoLean.Hydrology.Melsen2025Efficiency

open GeoLean.Statistics
open ForecastEfficiency
open AffineForecastScores (affine mean_affine mse_affine pairedKge_affine)
open PairedLeastSquares (fitted)
open scoped BigOperators

variable {Index : Type*} [Fintype Index] [Nonempty Index]

theorem equations_1_to_5 (sim benchmark obs : Index → ℝ)
    (hv : 0 < variance obs) (hb : 0 < mse benchmark obs) :
    let error := ∑ i, (sim i - obs i) ^ 2
    let initial := ∑ i, (obs i - mean obs) ^ 2
    nse sim obs = (initial - error) / initial ∧
      nse sim obs = 1 - (∑ i, (obs i - sim i) ^ 2) / initial ∧
      (nse sim obs - nse benchmark obs) / (1 - nse benchmark obs) =
        1 - mse sim obs / mse benchmark obs := by
  have hn : (Fintype.card Index : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hd : (∑ i, (obs i - mean obs) ^ 2) ≠ 0 := by
    intro h
    have := hv.ne'
    exact this (by rw [variance, Fintype.expect_eq_sum_div_card, h, zero_div])
  have hreversed : (∑ i, (obs i - sim i) ^ 2) = ∑ i, (sim i - obs i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  have heq : nse sim obs = 1 - (∑ i, (sim i - obs i) ^ 2) /
      (∑ i, (obs i - mean obs) ^ 2) := by
    simp only [nse, mse, variance, Fintype.expect_eq_sum_div_card, div_div_div_cancel_right₀ hn]
  dsimp only
  refine ⟨?_, hreversed ▸ heq, (SeasonalBenchmark.skill_eq_rescaled_nse sim benchmark obs hv hb).symm⟩
  rw [heq, sub_div, div_self hd]

theorem equation_6 {Group : Type*} [Fintype Group] [DecidableEq Group]
    (dayGroup : Index → Group) (sim obs : Index → ℝ)
    (hs : 0 < mse (SeasonalBenchmark.prediction dayGroup obs) obs) :
    let seasonal := SeasonalBenchmark.prediction dayGroup obs
    SeasonalBenchmark.skill sim seasonal obs =
      1 - (∑ i, (sim i - obs i) ^ 2) / (∑ i, (seasonal i - obs i) ^ 2) ∧
      SeasonalBenchmark.skill sim seasonal obs ≤ nse sim obs := by
  have hn : (Fintype.card Index : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨?_, SeasonalBenchmark.seasonal_skill_le_nse dayGroup sim obs hs⟩
  simp only [SeasonalBenchmark.skill, mse, Fintype.expect_eq_sum_div_card, div_div_div_cancel_right₀ hn]

/-- Section 4.3.2's wording with one common mean scale describes a
unit conversion. The cited time-specific relative error is a different score. -/
theorem common_mean_scaling_preserves_nse (sim obs : Index → ℝ) (h : mean obs ≠ 0) :
    nse (fun i => sim i / mean obs) (fun i => obs i / mean obs) = nse sim obs := by
  have hscale (series : Index → ℝ) :
      (fun i => series i / mean obs) = affine (mean obs)⁻¹ 0 series := by
    funext i
    simp [affine, div_eq_inv_mul]
  rw [hscale sim, hscale obs]
  exact PairedAffineInvariance.nse_common_affine sim obs (inv_ne_zero h) 0

omit [Nonempty Index] in
theorem equation_7 (sim obs : Index → ℝ)
    (hs : 0 < variance sim) (ho : 0 < variance obs) (hm : mean obs ≠ 0) :
    let r := pearson sim obs
    let a := standardDeviation sim / standardDeviation obs
    let b := mean sim / mean obs
    pairedKge sim obs = some (1 - Real.sqrt ((r - 1) ^ 2 + (a - 1) ^ 2 + (b - 1) ^ 2)) := by
  have h : 0 < standardDeviation sim ∧ 0 < standardDeviation obs ∧ mean obs ≠ 0 :=
    ⟨Real.sqrt_pos.2 hs, Real.sqrt_pos.2 ho, hm⟩
  simp [pairedKge, kgeComponents, h]

theorem nse_attains_lower_scores (obs : Index → ℝ) (target : ℝ)
    (hvar : 0 < variance obs) (ht : target ≤ 1) :
    ∃ sim : Index → ℝ, nse sim obs = target := by
  let shift := Real.sqrt ((1 - target) * variance obs)
  have hshift : shift ^ 2 = (1 - target) * variance obs :=
    Real.sq_sqrt (mul_nonneg (sub_nonneg.2 ht) hvar.le)
  refine ⟨affine 1 shift obs, ?_⟩
  rw [nse, mse_affine]
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add, hshift,
    mul_div_cancel_right₀ _ hvar.ne', sub_sub_cancel]

theorem kge_attains_lower_scores (obs : Index → ℝ) (target : ℝ)
    (hvar : 0 < variance obs) (hmean : mean obs ≠ 0) (ht : target ≤ 1) :
    ∃ sim : Index → ℝ, pairedKge sim obs = some target := by
  let shift := (1 - target) * mean obs
  refine ⟨affine 1 shift obs, ?_⟩
  rw [pairedKge_affine obs 1 shift (by norm_num) hvar hmean, kgeComponents]
  have hratio : shift / mean obs = 1 - target := mul_div_cancel_right₀ _ hmean
  simp only [hratio, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero, zero_add,
    add_sub_cancel_left, Real.sqrt_sq_eq_abs, abs_of_nonneg (sub_nonneg.2 ht), sub_sub_cancel]

/-- Aitken's p. 123 defines the fitted values by regressing gauged
discharge on simulated discharge. -/
theorem aitken_coefficient (sim obs : Index → ℝ)
    (hs : 0 < variance sim) (hv : 0 < variance obs) (hbias : mean sim ≠ mean obs) :
    nse (fitted sim obs) obs = pearson sim obs ^ 2 ∧
      nse sim obs < nse (fitted sim obs) obs :=
  ⟨AffineCalibrationSkill.coefficient_eq_pearson_sq sim obs hs hv,
    AffineCalibrationSkill.recalibration_strictly_improves_of_mean_bias sim obs hv hbias⟩

/-- A nonzero constant bias distinguishes the original cited regression
from fitting the simulations on the observations in the printed Eq. (A3). -/
theorem appendix_orientation_counterexample (obs : Index → ℝ) (shift : ℝ)
    (hv : 0 < variance obs) (hb : shift ≠ 0) :
    let sim := affine 1 shift obs
    mean sim ≠ mean obs ∧ nse (fitted obs sim) obs = nse sim obs ∧
      nse sim obs < nse (fitted sim obs) obs ∧ nse (fitted sim obs) obs = 1 := by
  let sim := affine 1 shift obs
  have hmean : mean sim ≠ mean obs := by
    change mean (affine 1 shift obs) ≠ mean obs
    rw [mean_affine, one_mul]
    intro h
    exact hb (by linarith)
  have hforward : fitted obs sim = sim := AffineCalibrationSkill.fitted_of_affine obs 1 shift
  have hundo : affine 1 (-shift) sim = obs := by
    funext i
    simp [sim, affine]
  have hback := AffineCalibrationSkill.fitted_of_affine sim 1 (-shift)
  rw [hundo] at hback
  refine ⟨hmean, ?_, AffineCalibrationSkill.recalibration_strictly_improves_of_mean_bias _ _ hv hmean, ?_⟩
  · rw [hforward]
  · rw [hback]
    exact (ExactForecastEfficiency.nse_eq_one_iff _ _ hv).2 rfl

end GeoLean.Hydrology.Melsen2025Efficiency

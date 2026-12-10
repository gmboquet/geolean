import GeoLean.Statistics.ZamoNaveauCRPSQuantileTheory
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Rounding certificate for the standard-normal reference in Protocol 1

The printed seven-place reference value follows from elementary real
interval bounds for the exponential and pi, and an explicit bound on
the omitted Gaussian moment terms.
-/

namespace GeoLean.Statistics.ZamoNaveauCRPSNormalReference

open ContinuousRankedProbabilityScore (score)
open GaussianShiftedMomentTruncation
open ZamoNaveauCRPSQuantileTheory (protocolOneObservation)

noncomputable section

private def shift : ℝ := 0 - protocolOneObservation

private def normalTerm (k : ℕ) : ℝ := summand 1 shift 1 k

private def normalRatio (k : ℕ) : ℝ := ratio 1 shift 1 k

private theorem sqrt_div_pi_bounds (a lo hi : ℝ) (ha : 0 ≤ a) (hl : 0 ≤ lo) (hh : 0 ≤ hi)
    (hla : lo^2 * 3.14159265358979323847 ≤ a)
    (hah : a ≤ hi^2 * 3.14159265358979323846) :
    lo ≤ Real.sqrt (a / Real.pi) ∧ Real.sqrt (a / Real.pi) ≤ hi := by
  have hq : 0 ≤ a / Real.pi := div_nonneg ha Real.pi_pos.le
  have hlow : lo^2 ≤ a / Real.pi :=
    (le_div_iff₀ Real.pi_pos).2
      ((mul_le_mul_of_nonneg_left Real.pi_lt_d20.le (sq_nonneg lo)).trans hla)
  have hhigh : a / Real.pi ≤ hi^2 :=
    (div_le_iff₀ Real.pi_pos).2
      (hah.trans (mul_le_mul_of_nonneg_left Real.pi_gt_d20.le (sq_nonneg hi)))
  rw [← Real.sq_sqrt hq] at hlow hhigh
  exact ⟨(sq_le_sq₀ hl (Real.sqrt_nonneg _)).1 hlow, (sq_le_sq₀ (Real.sqrt_nonneg _) hh).1 hhigh⟩

private theorem first_term_bounds : (0.7950650448 : ℝ) ≤ normalTerm 0 ∧ normalTerm 0 ≤ 0.7950650460 := by
  obtain ⟨hs₀, hs₁⟩ := sqrt_div_pi_bounds 2 0.7978845607 0.7978845609
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let x := -GaussianShiftedAbsoluteMoments.shiftExponent shift 1
  have hx : |x| ≤ 1 := by
    norm_num [x, shift, protocolOneObservation, GaussianShiftedAbsoluteMoments.shiftExponent]
  have h := Real.exp_bound (n := 4) hx (by decide)
  have he : 0.9964662613 ≤ Real.exp x ∧ Real.exp x ≤ 0.9964662616 := by
    obtain ⟨h₀, h₁⟩ := abs_le.mp h
    norm_num [x, shift, protocolOneObservation, GaussianShiftedAbsoluteMoments.shiftExponent,
      Finset.sum_range_succ, Nat.factorial] at h₀ h₁ ⊢
    constructor <;> linarith
  have hbase : normalTerm 0 = Real.exp x * Real.sqrt (2 / Real.pi) := by
    simp [normalTerm, summand, GaussianShiftedAbsoluteMoments.coefficient,
      GaussianAbsoluteMoments.moment_one, x]
  rw [hbase]
  constructor
  · have hlow := mul_le_mul he.1 hs₀ (by norm_num) (Real.exp_pos x).le
    exact (by norm_num : (0.7950650448 : ℝ) ≤ 0.9964662613 * 0.7978845607).trans hlow
  · have hhigh := mul_le_mul he.2 hs₁ (Real.sqrt_nonneg _) (by norm_num)
    exact hhigh.trans (by norm_num)

private theorem half_pair_bounds :
    (0.5641895834 : ℝ) ≤ GaussianAbsoluteMoments.moment 1 (1 + 1) / 2 ∧
      GaussianAbsoluteMoments.moment 1 (1 + 1) / 2 ≤ 0.5641895837 := by
  obtain ⟨hs₀, hs₁⟩ := sqrt_div_pi_bounds 4 (2 * 0.5641895834) (2 * 0.5641895837)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hf : GaussianAbsoluteMoments.moment 1 (1 + 1) = Real.sqrt (4 / Real.pi) := by
    rw [GaussianAbsoluteMoments.moment_one]
    norm_num
  rw [hf]
  constructor <;> linarith

private theorem normal_step (k : ℕ) : normalTerm (k + 1) = normalRatio k * normalTerm k :=
  summand_step 1 one_pos shift one_ne_zero k

private theorem three_terms :
    partialMoment 1 shift 1 3 =
      normalTerm 0 * (1 + normalRatio 0 + normalRatio 1 * normalRatio 0) := by
  simp only [partialMoment, if_neg one_ne_zero, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add]
  change normalTerm 0 + normalTerm 1 + normalTerm 2 = _
  rw [normal_step 1, normal_step 0]
  ring

private theorem fourth_term :
    normalTerm 3 = normalTerm 0 * (normalRatio 2 * normalRatio 1 * normalRatio 0) := by
  rw [normal_step 2, normal_step 1, normal_step 0]
  ring

theorem protocol_one_score_rounding :
    (0.23651775 : ℝ) < score (ProbabilityTheory.gaussianReal 0 1) protocolOneObservation ∧
      score (ProbabilityTheory.gaussianReal 0 1) protocolOneObservation < 0.23651785 := by
  obtain ⟨hb₀, hb₁⟩ := first_term_bounds
  obtain ⟨hp₀, hp₁⟩ := half_pair_bounds
  have hfactor : 0 ≤ 1 + normalRatio 0 + normalRatio 1 * normalRatio 0 := by
    norm_num [normalRatio, ratio, shift, protocolOneObservation, GaussianShiftedAbsoluteMoments.shiftExponent]
  have hfactor' : 0 ≤ normalRatio 2 * normalRatio 1 * normalRatio 0 := by
    norm_num [normalRatio, ratio, shift, protocolOneObservation, GaussianShiftedAbsoluteMoments.shiftExponent]
  have hpmin := mul_le_mul_of_nonneg_right hb₀ hfactor
  have hpmax := mul_le_mul_of_nonneg_right hb₁ hfactor
  have htmax := mul_le_mul_of_nonneg_right hb₁ hfactor'
  have hshift : GaussianShiftedAbsoluteMoments.shiftExponent shift 1 ≤ 1 / 2 := by
    norm_num [shift, protocolOneObservation, GaussianShiftedAbsoluteMoments.shiftExponent]
  obtain ⟨h₀, h₁⟩ := small_shift_remainder 1 one_pos (by norm_num) shift hshift 3 (by decide)
  change _ - partialMoment 1 shift 1 3 ≤ 2 * normalTerm 3 at h₁
  rw [three_terms] at h₀ h₁
  rw [fourth_term] at h₁
  rw [GaussianCRPS.score_eq_gaussian_absolute_moments]
  change _ < GaussianShiftedAbsoluteMoments.moment 1 shift 1 - _ ∧ _ < _
  norm_num [normalRatio, ratio, shift, protocolOneObservation, GaussianShiftedAbsoluteMoments.shiftExponent]
    at hpmin hpmax htmax h₀ h₁ ⊢
  constructor <;> linarith

end

end GeoLean.Statistics.ZamoNaveauCRPSNormalReference

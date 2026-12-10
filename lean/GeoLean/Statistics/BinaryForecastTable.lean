import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Binary forecast verification tables

Rows are forecasts and columns are observations. Cells can be frequencies
or expected counts. Theorems use explicit denominator and positivity
conditions, including when a boundary table has empty cells.
-/

namespace GeoLean.Statistics.BinaryForecastTable

noncomputable section

structure Table where
  hit : ℝ
  falseAlarm : ℝ
  miss : ℝ
  correctRejection : ℝ

def observedYes (t : Table) : ℝ := t.hit + t.miss
def observedNo (t : Table) : ℝ := t.falseAlarm + t.correctRejection
def forecastYes (t : Table) : ℝ := t.hit + t.falseAlarm
def forecastNo (t : Table) : ℝ := t.miss + t.correctRejection
def total (t : Table) : ℝ := observedYes t + observedNo t
def baseRate (t : Table) : ℝ := observedYes t / total t
def bias (t : Table) : ℝ := forecastYes t / observedYes t

def hitRate (t : Table) : ℝ := t.hit / observedYes t
def falseAlarmRate (t : Table) : ℝ := t.falseAlarm / observedNo t
def eventGivenYes (t : Table) : ℝ := t.hit / forecastYes t
def eventGivenNo (t : Table) : ℝ := t.miss / forecastNo t
def accuracy (t : Table) : ℝ := (t.hit + t.correctRejection) / total t

def diagonal (t : Table) : ℝ := t.hit * t.correctRejection
def offDiagonal (t : Table) : ℝ := t.falseAlarm * t.miss
def determinant (t : Table) : ℝ := diagonal t - offDiagonal t
def oddsRatio (t : Table) : ℝ := diagonal t / offDiagonal t
def oddsSkill (t : Table) : ℝ := determinant t / (diagonal t + offDiagonal t)
def peirceSkill (t : Table) : ℝ := hitRate t - falseAlarmRate t

def complement (t : Table) : Table :=
  ⟨t.correctRejection, t.miss, t.falseAlarm, t.hit⟩

def transpose (t : Table) : Table :=
  ⟨t.hit, t.miss, t.falseAlarm, t.correctRejection⟩

/-- Positive row and column multipliers alter the margin weights while
preserving the odds ratio. -/
def rescale (t : Table) (yesRow noRow yesCol noCol : ℝ) : Table :=
  ⟨yesRow * yesCol * t.hit, yesRow * noCol * t.falseAlarm,
   noRow * yesCol * t.miss, noRow * noCol * t.correctRejection⟩

/-- Reassign a fraction of positive forecasts to negative forecasts.
For a fraction in [0,1], this is uniform random rejection in expectation. -/
def hedge (t : Table) (rejected : ℝ) : Table :=
  ⟨(1 - rejected) * t.hit, (1 - rejected) * t.falseAlarm,
   t.miss + rejected * t.hit, t.correctRejection + rejected * t.falseAlarm⟩

def independentCounts (t : Table) : Table :=
  ⟨forecastYes t * observedYes t / total t, forecastYes t * observedNo t / total t,
   forecastNo t * observedYes t / total t, forecastNo t * observedNo t / total t⟩

theorem observed_margins_hedge (t : Table) (α : ℝ) :
    observedYes (hedge t α) = observedYes t ∧ observedNo (hedge t α) = observedNo t := by
  constructor <;> (simp only [observedYes, observedNo, hedge]; ring)

theorem rates_hedge (t : Table) (α : ℝ) :
    hitRate (hedge t α) = (1 - α) * hitRate t ∧
      falseAlarmRate (hedge t α) = (1 - α) * falseAlarmRate t ∧
      bias (hedge t α) = (1 - α) * bias t ∧
      peirceSkill (hedge t α) = (1 - α) * peirceSkill t := by
  obtain ⟨hy, hn⟩ := observed_margins_hedge t α
  have hh : hitRate (hedge t α) = (1 - α) * hitRate t := by
    rw [hitRate, hy, hitRate, hedge, mul_div_assoc]
  have hf : falseAlarmRate (hedge t α) = (1 - α) * falseAlarmRate t := by
    rw [falseAlarmRate, hn, falseAlarmRate, hedge, mul_div_assoc]
  refine ⟨hh, hf, ?_, by rw [peirceSkill, hh, hf, peirceSkill, mul_sub]⟩
  rw [bias, hy, bias, forecastYes, hedge, ← mul_add, mul_div_assoc, forecastYes]

theorem hedging_removes_positive_bias (t : Table) (h : observedYes t ≠ 0)
    (hf : forecastYes t ≠ 0) :
    bias (hedge t ((t.falseAlarm - t.miss) / forecastYes t)) = 1 := by
  rw [(rates_hedge t _).2.2.1, bias]
  field_simp [h, hf]
  unfold forecastYes observedYes
  ring

theorem peirce_eq_determinant (t : Table) (h : observedYes t ≠ 0) (hf : observedNo t ≠ 0) :
    peirceSkill t = determinant t / (observedYes t * observedNo t) := by
  unfold peirceSkill hitRate falseAlarmRate determinant diagonal offDiagonal
  field_simp [h, hf]
  unfold observedYes observedNo
  ring

theorem peirce_transpose_product (t : Table)
    (hy : observedYes t ≠ 0) (hn : observedNo t ≠ 0)
    (fy : forecastYes t ≠ 0) (fn : forecastNo t ≠ 0) :
    peirceSkill t * peirceSkill (transpose t) =
      determinant t ^ 2 / (observedYes t * observedNo t * forecastYes t * forecastNo t) := by
  have hd : determinant (transpose t) = determinant t := by
    unfold determinant diagonal offDiagonal transpose
    ring
  rw [peirce_eq_determinant t hy hn, peirce_eq_determinant (transpose t) fy fn, hd]
  change _ / (observedYes t * observedNo t) * (_ / (forecastYes t * forecastNo t)) = _
  field_simp [hy, hn, fy, fn]

theorem odds_and_skill_complement (t : Table) :
    oddsRatio (complement t) = oddsRatio t ∧ oddsSkill (complement t) = oddsSkill t := by
  simp [oddsRatio, oddsSkill, determinant, diagonal, offDiagonal, complement, mul_comm]

theorem odds_and_skill_transpose (t : Table) :
    oddsRatio (transpose t) = oddsRatio t ∧ oddsSkill (transpose t) = oddsSkill t := by
  simp [oddsRatio, oddsSkill, determinant, diagonal, offDiagonal, transpose, mul_comm]

theorem odds_and_skill_rescale (t : Table) (yr nr yc nc : ℝ)
    (hyr : yr ≠ 0) (hnr : nr ≠ 0) (hyc : yc ≠ 0) (hnc : nc ≠ 0) :
    oddsRatio (rescale t yr nr yc nc) = oddsRatio t ∧
      oddsSkill (rescale t yr nr yc nc) = oddsSkill t := by
  let scale := yr * nr * yc * nc
  have hs : scale ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hyr hnr) hyc) hnc
  have hd : diagonal (rescale t yr nr yc nc) = scale * diagonal t := by
    unfold diagonal rescale scale
    ring
  have hf : offDiagonal (rescale t yr nr yc nc) = scale * offDiagonal t := by
    unfold offDiagonal rescale scale
    ring
  rw [oddsRatio, oddsRatio, oddsSkill, oddsSkill, determinant, determinant, hd, hf,
    ← mul_sub, ← mul_add, mul_div_mul_left _ _ hs, mul_div_mul_left _ _ hs]
  exact ⟨rfl, rfl⟩

theorem odds_eq_cross_ratio_of_rates (t : Table)
    (h₁ : observedYes t ≠ 0) (h₂ : observedNo t ≠ 0) :
    oddsRatio t = (hitRate t * (1 - falseAlarmRate t)) /
      (falseAlarmRate t * (1 - hitRate t)) := by
  have hy : 1 - hitRate t = t.miss / observedYes t := by
    unfold hitRate
    field_simp [h₁]
    unfold observedYes
    ring
  have hn : 1 - falseAlarmRate t = t.correctRejection / observedNo t := by
    unfold falseAlarmRate
    field_simp [h₂]
    unfold observedNo
    ring
  rw [hy, hn, oddsRatio, hitRate, falseAlarmRate, div_mul_div_comm, div_mul_div_comm,
    mul_comm (observedNo t) (observedYes t), div_div_div_cancel_right₀ (mul_ne_zero h₁ h₂),
    diagonal, offDiagonal]

theorem oddsSkill_eq_odds_transform (t : Table) (h : offDiagonal t ≠ 0) :
    oddsSkill t = (oddsRatio t - 1) / (oddsRatio t + 1) := by
  rw [oddsSkill, oddsRatio, ← div_self h, ← sub_div, ← add_div, div_div_div_cancel_right₀ h,
    determinant]

theorem oddsSkill_in_closed_unit_interval (t : Table)
    (h₁ : 0 ≤ diagonal t) (h₂ : 0 ≤ offDiagonal t) (h : 0 < diagonal t + offDiagonal t) :
    -(1 : ℝ) ≤ oddsSkill t ∧ oddsSkill t ≤ 1 := by
  unfold oddsSkill determinant
  rw [le_div_iff₀ h, div_le_one h]
  constructor <;> linarith

theorem independence_preserves_margins (t : Table) (h : total t ≠ 0) :
    observedYes (independentCounts t) = observedYes t ∧
      observedNo (independentCounts t) = observedNo t ∧
      forecastYes (independentCounts t) = forecastYes t ∧
      forecastNo (independentCounts t) = forecastNo t := by
  simp only [observedYes, observedNo, forecastYes, forecastNo, independentCounts]
  unfold total observedYes observedNo at h ⊢
  constructor
  · field_simp [h]; ring
  constructor
  · field_simp [h]; ring
  constructor <;> field_simp [h]

theorem independentCounts_zero_determinant (t : Table) :
    determinant (independentCounts t) = 0 := by
  unfold determinant diagonal offDiagonal independentCounts
  simp only [div_mul_div_comm]
  rw [show forecastYes t * observedYes t * (forecastNo t * observedNo t) =
    forecastYes t * observedNo t * (forecastNo t * observedYes t) by ring, sub_self]

end

end GeoLean.Statistics.BinaryForecastTable

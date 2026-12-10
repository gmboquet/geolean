import GeoLean.Statistics.BinaryForecastTable

/-! # Constant-odds ROC curves and forecast hedging -/

namespace GeoLean.Statistics.OddsRatioRoc

open BinaryForecastTable

noncomputable section

def oddsFromRates (hit alarm : ℝ) : ℝ := hit * (1 - alarm) / (alarm * (1 - hit))

def skillDenominator (hit alarm : ℝ) : ℝ := hit + alarm - 2 * hit * alarm

def skillFromRates (hit alarm : ℝ) : ℝ := (hit - alarm) / skillDenominator hit alarm

def rocHitRate (odds alarm : ℝ) : ℝ := odds * alarm / (1 - alarm + odds * alarm)

theorem roc_is_odds_contour (hit alarm : ℝ) (hh : hit < 1) (ha : 0 < alarm)
    (ha' : alarm < 1) :
    rocHitRate (oddsFromRates hit alarm) alarm = hit := by
  have hn : oddsFromRates hit alarm * alarm = hit * (1 - alarm) / (1 - hit) := by
    unfold oddsFromRates
    field_simp [ha.ne', (sub_pos.2 hh).ne']
  have hs : 1 - alarm + hit * (1 - alarm) / (1 - hit) = (1 - alarm) / (1 - hit) := by
    field_simp [(sub_pos.2 hh).ne']
    ring
  unfold rocHitRate
  rw [hn, hs, div_div_div_cancel_right₀ (sub_pos.2 hh).ne']
  exact mul_div_cancel_right₀ _ (sub_pos.2 ha').ne'

theorem oddsSkill_eq_skillFromRates (t : Table)
    (hy : observedYes t ≠ 0) (hn : observedNo t ≠ 0) :
    oddsSkill t = skillFromRates (hitRate t) (falseAlarmRate t) := by
  have hsum : skillDenominator (hitRate t) (falseAlarmRate t) =
      (diagonal t + offDiagonal t) / (observedYes t * observedNo t) := by
    unfold skillDenominator hitRate falseAlarmRate
    field_simp [hy, hn]
    unfold diagonal offDiagonal observedYes observedNo
    ring
  unfold skillFromRates
  rw [hsum]
  change oddsSkill t = peirceSkill t / _
  rw [peirce_eq_determinant t hy hn, div_div_div_cancel_right₀ (mul_ne_zero hy hn)]
  rfl

theorem skillDenominator_pos (hit alarm : ℝ) (hh : 0 < hit) (hh' : hit < 1)
    (ha : 0 < alarm) (ha' : alarm < 1) : 0 < skillDenominator hit alarm := by
  have h : skillDenominator hit alarm = hit * (1 - alarm) + alarm * (1 - hit) := by
    unfold skillDenominator
    ring
  rw [h]
  exact add_pos (mul_pos hh (sub_pos.2 ha')) (mul_pos ha (sub_pos.2 hh'))

/-- Exact change under uniform rejection of a fraction of positive
forecasts. A partially retained row has nonzero common scale. -/
theorem skill_hedge_formula (hit alarm α : ℝ) (hα : α ≠ 1) :
    skillFromRates ((1 - α) * hit) ((1 - α) * alarm) =
      (hit - alarm) / (skillDenominator hit alarm + 2 * α * hit * alarm) := by
  have hd : skillDenominator ((1 - α) * hit) ((1 - α) * alarm) =
      (1 - α) * (skillDenominator hit alarm + 2 * α * hit * alarm) := by
    unfold skillDenominator
    ring
  rw [skillFromRates, hd, ← mul_sub,
    mul_div_mul_left _ _ (sub_ne_zero.mpr (Ne.symm hα))]

theorem first_order_hedge_remainder (score change : ℝ) (h : 1 + change ≠ 0) :
    score / (1 + change) - score * (1 - change) = score * change ^ 2 / (1 + change) := by
  field_simp [h]
  ring

theorem hedge_quadratic_error_bound (score change : ℝ) (hs : 0 ≤ score) (hc : 0 ≤ change) :
    |score / (1 + change) - score * (1 - change)| ≤ score * change ^ 2 := by
  have hden : 0 < 1 + change := by linarith
  rw [first_order_hedge_remainder _ _ hden.ne', abs_of_nonneg (by positivity)]
  exact div_le_self (mul_nonneg hs (sq_nonneg _)) (by linarith)

theorem complement_rates_invariant (hit alarm : ℝ) :
    (1 - alarm) - (1 - hit) = hit - alarm ∧
      skillFromRates (1 - alarm) (1 - hit) = skillFromRates hit alarm := by
  have hn : (1 - alarm) - (1 - hit) = hit - alarm := by ring
  have hd : skillDenominator (1 - alarm) (1 - hit) = skillDenominator hit alarm := by
    unfold skillDenominator
    ring
  exact ⟨hn, by rw [skillFromRates, hn, hd]; rfl⟩

/-- The quadratic for recovering the reciprocal false alarm rate
from nondegenerate hit and false alarm rates. -/
theorem inverse_rate_quadratic (hit alarm : ℝ) (hh : hit < 1) (ha : 0 < alarm) :
    let p := hit - alarm
    let θ := oddsFromRates hit alarm
    let x := 1 / alarm
    p * x ^ 2 + (1 - p) * (1 - θ) * x - (1 - θ) = 0 := by
  dsimp only
  unfold oddsFromRates
  field_simp [ha.ne', (sub_pos.2 hh).ne']
  ring

/-- On the interior away from zero Peirce skill, equal Peirce and odds
skills identify the rate pair up to interchange of event and nonevent. -/
theorem rate_pair_identical_up_to_complement (hit alarm hit' alarm' : ℝ)
    (hd : skillDenominator hit alarm ≠ 0) (hd' : skillDenominator hit' alarm' ≠ 0)
    (hp : hit - alarm ≠ 0) (hpeirce : hit - alarm = hit' - alarm')
    (hskill : skillFromRates hit alarm = skillFromRates hit' alarm') :
    (hit = hit' ∧ alarm = alarm') ∨ (hit' = 1 - alarm ∧ alarm' = 1 - hit) := by
  have hden : skillDenominator hit alarm = skillDenominator hit' alarm' := by
    unfold skillFromRates at hskill
    have hcross := (div_eq_div_iff hd hd').1 hskill
    rw [← hpeirce] at hcross
    exact (mul_left_cancel₀ hp hcross).symm
  have hsub : hit' = alarm' + (hit - alarm) := by linarith
  rw [hsub] at hden
  unfold skillDenominator at hden
  have hfactor : (alarm - alarm') * (1 - hit - alarm') = 0 := by
    nlinarith
  rcases mul_eq_zero.1 hfactor with heq | hcomp
  · exact Or.inl ⟨by linarith, sub_eq_zero.1 heq⟩
  · exact Or.inr ⟨by linarith, by linarith⟩

theorem printed_rate_jacobian_factor (hit alarm : ℝ) :
    (2 * hit * (1 - hit) - 2 * alarm * (1 - alarm)) / skillDenominator hit alarm ^ 2 =
      2 * (hit - alarm) * (1 - hit - alarm) / skillDenominator hit alarm ^ 2 := by
  congr 1
  ring

end

end GeoLean.Statistics.OddsRatioRoc

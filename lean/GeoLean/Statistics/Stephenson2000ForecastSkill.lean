import GeoLean.Statistics.BinaryForecastScores
import GeoLean.Statistics.BinaryForecastUncertainty
import GeoLean.Statistics.OddsRatioRoc

/-!
# Stephenson (2000), odds-ratio forecast verification

DOI 10.1175/1520-0434(2000)015<0221:UOTORF>2.0.CO;2. Finley's tables
are specified by their printed counts. The Wilson and delta-method
computations are conditional on their stated sampling model.
-/

namespace GeoLean.Statistics.Stephenson2000ForecastSkill

open BinaryForecastTable BinaryForecastScores BinaryForecastUncertainty OddsRatioRoc

noncomputable section

def finley : Table := ⟨28, 72, 23, 2680⟩
def finleyHedgedRounded : Table := ⟨14, 37, 37, 2715⟩
def finleyIndependentRounded : Table := ⟨2, 98, 49, 2654⟩

theorem finley_margins_and_benchmark_accuracy :
    total finley = 2803 ∧ observedYes finley = 51 ∧ forecastYes finley = 100 ∧
      bias finley = 100 / 51 ∧ accuracy finley = 2708 / 2803 ∧
      accuracy finley < accuracy ⟨0, 0, 51, 2752⟩ := by
  norm_num [total, observedYes, observedNo, forecastYes, bias, accuracy, finley]

theorem finley_expected_hedging_exact :
    (hedge finley (49 / 100)).hit = 1428 / 100 ∧
      (hedge finley (49 / 100)).falseAlarm = 3672 / 100 ∧
      (hedge finley (49 / 100)).miss = 3672 / 100 ∧
      (hedge finley (49 / 100)).correctRejection = 271528 / 100 ∧
      bias (hedge finley (49 / 100)) = 1 := by
  norm_num [finley, hedge, bias, forecastYes, observedYes]

theorem finley_exact_random_null :
    (independentCounts finley).hit = 5100 / 2803 ∧
      oddsRatio (independentCounts finley) = 1 ∧
      oddsSkill (independentCounts finley) = 0 ∧
      1 < oddsRatio finleyIndependentRounded := by
  norm_num [finley, finleyIndependentRounded, independentCounts, total, forecastYes,
    forecastNo, observedYes, observedNo, oddsRatio, oddsSkill, determinant, diagonal, offDiagonal]

theorem finley_odds_and_skill_values :
    oddsRatio finley = 9380 / 207 ∧
      oddsRatio finleyHedgedRounded = 38010 / 1369 ∧
      oddsSkill finley = 9173 / 9587 ∧
      oddsSkill finleyHedgedRounded = 36641 / 39379 ∧
      oddsSkill finleyIndependentRounded = 253 / 5055 := by
  norm_num [finley, finleyHedgedRounded, finleyIndependentRounded,
    oddsRatio, oddsSkill, determinant, diagonal, offDiagonal]

/-- The rounded hedged table's exact score is below the lower boundary
for rounding to Table 7's displayed 0.931. -/
theorem printed_hedged_score_rounding_discrepancy :
    oddsSkill finleyHedgedRounded < 9305 / 10000 := by
  rw [finley_odds_and_skill_values.2.2.2.1]
  norm_num

theorem realized_hedging_changes_odds_and_bias :
    bias (hedge finley (49 / 100)) < bias finley ∧
      oddsRatio (hedge finley (49 / 100)) < oddsRatio finley ∧
      oddsSkill (hedge finley (49 / 100)) < oddsSkill finley := by
  norm_num [finley, hedge, bias, forecastYes, observedYes,
    oddsRatio, oddsSkill, determinant, diagonal, offDiagonal]

theorem equation_7 (t : Table) (hy : observedYes t ≠ 0) :
    eventGivenYes t = hitRate t / bias t := by
  unfold eventGivenYes hitRate bias
  rw [div_div_div_cancel_right₀ hy]

theorem equation_8 (t : Table) (hy : observedYes t ≠ 0) (hn : observedNo t ≠ 0)
    (hf : t.falseAlarm ≠ 0) :
    eventGivenNo t = falseAlarmRate t * (1 - hitRate t) /
      (falseAlarmRate t - hitRate t + bias t * (1 - falseAlarmRate t)) := by
  have hnum : falseAlarmRate t * (1 - hitRate t) =
      (t.falseAlarm * t.miss) / (observedYes t * observedNo t) := by
    unfold falseAlarmRate hitRate
    field_simp [hy, hn]
    unfold observedYes
    ring
  have hden : falseAlarmRate t - hitRate t + bias t * (1 - falseAlarmRate t) =
      (t.falseAlarm * forecastNo t) / (observedYes t * observedNo t) := by
    unfold falseAlarmRate hitRate bias
    field_simp [hy, hn]
    unfold observedYes observedNo forecastYes forecastNo
    ring
  rw [hnum, hden, div_div_div_cancel_right₀ (mul_ne_zero hy hn),
    mul_div_mul_left _ _ hf, eventGivenNo]

/-- Table 6's bias-hit-alarm coordinates determine the counts when the
false-alarm cell and both observation margins are nonzero. -/
theorem bhf_reconstructs_table (t : Table) (hy : observedYes t ≠ 0) (hn : observedNo t ≠ 0)
    (ht : total t ≠ 0) (hb : t.falseAlarm ≠ 0) :
    let B := bias t
    let H := hitRate t
    let F := falseAlarmRate t
    let n := total t / (B - H + F)
    t = ⟨F * H * n, F * (B - H) * n, F * (1 - H) * n, (1 - F) * (B - H) * n⟩ := by
  have hden : bias t - hitRate t + falseAlarmRate t =
      t.falseAlarm * total t / (observedYes t * observedNo t) := by
    unfold bias hitRate falseAlarmRate
    field_simp [hy, hn]
    unfold total forecastYes observedYes observedNo
    ring
  have hscale : total t / (bias t - hitRate t + falseAlarmRate t) =
      observedYes t * observedNo t / t.falseAlarm := by
    rw [hden]
    field_simp [ht, hb, hy, hn]
  dsimp only
  rw [hscale]
  obtain ⟨a, b, c, d⟩ := t
  change a + c ≠ 0 at hy
  change b + d ≠ 0 at hn
  change b ≠ 0 at hb
  simp only [bias, hitRate, falseAlarmRate, forecastYes, observedYes, observedNo, Table.mk.injEq]
  exact ⟨by field_simp [hy, hn, hb], by field_simp [hy, hn, hb]; ring,
    by field_simp [hy, hn, hb]; ring, by field_simp [hy, hn, hb]; ring⟩

theorem equation_12 (t : Table) (ha : 0 < t.hit) (hb : 0 < t.falseAlarm)
    (hc : 0 < t.miss) (hd : 0 < t.correctRejection) :
    Real.log (oddsRatio t) =
      Real.log t.hit + Real.log t.correctRejection - Real.log t.falseAlarm - Real.log t.miss := by
  unfold oddsRatio diagonal offDiagonal
  rw [Real.log_div (mul_pos ha hd).ne' (mul_pos hb hc).ne', Real.log_mul ha.ne' hd.ne',
    Real.log_mul hb.ne' hc.ne']
  ring

theorem equations_25_and_26 (t : Table) (α : ℝ)
    (hα : α ≠ 1) (hy : observedYes t ≠ 0) (hn : observedNo t ≠ 0) :
    oddsSkill (hedge t α) = peirceSkill t /
      (skillDenominator (hitRate t) (falseAlarmRate t) +
        2 * α * hitRate t * falseAlarmRate t) := by
  obtain ⟨hy', hn'⟩ := observed_margins_hedge t α
  obtain ⟨hrh, hrf, _, _⟩ := rates_hedge t α
  rw [oddsSkill_eq_skillFromRates _ (hy' ▸ hy) (hn' ▸ hn), hrh, hrf,
    skill_hedge_formula _ _ _ hα, peirceSkill]

theorem peirce_product_eq_pearson (t : Table) (ht : total t ≠ 0)
    (oy : observedYes t ≠ 0) (on : observedNo t ≠ 0)
    (fy : forecastYes t ≠ 0) (fn : forecastNo t ≠ 0) :
    peirceSkill t * peirceSkill (transpose t) = pearsonChiSquare t / total t := by
  rw [peirce_transpose_product t oy on fy fn, pearson_chi_square_normalized t ht oy on fy fn]

theorem equation_30_rate_factorization (hit alarm : ℝ) (h : hit - alarm ≠ 0) :
    (hit - alarm) / skillDenominator hit alarm ^ 2 =
      skillFromRates hit alarm ^ 2 / (hit - alarm) := by
  have hp : (hit - alarm) ^ 2 / (hit - alarm) = hit - alarm := by
    rw [pow_two, mul_div_cancel_right₀ _ h]
  unfold skillFromRates
  rw [div_pow, div_div, mul_comm (skillDenominator hit alarm ^ 2) (hit - alarm), ← div_div, hp]

/-- Two positive, equally sized tables with rare observed events have
identical bias, Peirce skill and odds-ratio skill. Both rates differ. -/
theorem odds_peirce_bias_do_not_determine_table :
    let t₁ : Table := ⟨3, 4, 2, 16⟩
    let t₂ : Table := ⟨8, 6, 2, 9⟩
    total t₁ = 25 ∧ total t₂ = 25 ∧ baseRate t₁ < 1 / 2 ∧ baseRate t₂ < 1 / 2 ∧
      bias t₁ = bias t₂ ∧ oddsSkill t₁ = oddsSkill t₂ ∧ peirceSkill t₁ = peirceSkill t₂ ∧
      hitRate t₁ ≠ hitRate t₂ ∧ falseAlarmRate t₁ ≠ falseAlarmRate t₂ := by
  norm_num [total, baseRate, observedYes, observedNo, forecastYes, bias, oddsSkill, determinant,
    diagonal, offDiagonal, peirceSkill, hitRate, falseAlarmRate]

theorem printed_jacobian_can_vanish_off_diagonal :
    let h : ℝ := 3 / 4
    let f : ℝ := 1 / 4
    h ≠ f ∧ (2 * h * (1 - h) - 2 * f * (1 - f)) / skillDenominator h f ^ 2 = 0 := by
  norm_num

/-- The positive-count plug-in log-odds statistic exceeds the paper's
critical separation. This inequality alone makes no sampling claim. -/
theorem finley_log_odds_exceeds_critical_separation :
    (196 / 100 : ℝ) * Real.sqrt (logOddsVariance finley) < Real.log (oddsRatio finley) := by
  have hv : Real.sqrt (logOddsVariance finley) ≤ 31 / 100 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by norm_num [logOddsVariance, finley]⟩
  have hodds : 0 < oddsRatio finley := by rw [finley_odds_and_skill_values.1]; norm_num
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.2 hodds)
  rw [Real.log_inv, finley_odds_and_skill_values.1] at hlog
  have hr : (196 / 100 : ℝ) * (31 / 100) < 1 - (9380 / 207 : ℝ)⁻¹ := by norm_num
  rw [finley_odds_and_skill_values.1]
  exact (mul_le_mul_of_nonneg_left hv (by norm_num)).trans_lt (hr.trans_le (by linarith))

end

end GeoLean.Statistics.Stephenson2000ForecastSkill

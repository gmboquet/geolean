import GeoLean.Statistics.BinaryForecastTable

/-! # Scores based on the margins of binary forecast tables -/

namespace GeoLean.Statistics.BinaryForecastScores

open BinaryForecastTable

noncomputable section

def heidkeSkill (t : Table) : ℝ :=
  2 * determinant t / (observedYes t * forecastNo t + forecastYes t * observedNo t)

def criticalSuccess (t : Table) : ℝ :=
  t.hit / (t.hit + t.falseAlarm + t.miss)

def pearsonChiSquare (t : Table) : ℝ :=
  let e := independentCounts t
  (t.hit - e.hit) ^ 2 / e.hit + (t.falseAlarm - e.falseAlarm) ^ 2 / e.falseAlarm +
    (t.miss - e.miss) ^ 2 / e.miss +
    (t.correctRejection - e.correctRejection) ^ 2 / e.correctRejection

def logLikelihoodRatio (t : Table) : ℝ :=
  let e := independentCounts t
  2 * (t.hit * Real.log (t.hit / e.hit) + t.falseAlarm * Real.log (t.falseAlarm / e.falseAlarm) +
    t.miss * Real.log (t.miss / e.miss) +
    t.correctRejection * Real.log (t.correctRejection / e.correctRejection))

theorem accuracy_complement (t : Table) : accuracy (complement t) = accuracy t := by
  simp [accuracy, total, observedYes, observedNo, complement, add_comm, add_left_comm]

theorem accuracy_transpose (t : Table) : accuracy (transpose t) = accuracy t := by
  simp [accuracy, total, observedYes, observedNo, transpose, add_comm, add_left_comm]

theorem heidke_complement (t : Table) : heidkeSkill (complement t) = heidkeSkill t := by
  simp [heidkeSkill, determinant, diagonal, offDiagonal, observedYes, observedNo, forecastYes,
    forecastNo, complement, mul_comm, add_comm]

theorem heidke_transpose (t : Table) : heidkeSkill (transpose t) = heidkeSkill t := by
  simp [heidkeSkill, determinant, diagonal, offDiagonal, observedYes, observedNo, forecastYes,
    forecastNo, transpose, mul_comm, add_comm]

theorem peirce_complement (t : Table) (hy : observedYes t ≠ 0) (hn : observedNo t ≠ 0) :
    peirceSkill (complement t) = peirceSkill t := by
  have hy' : observedNo (complement t) = observedYes t := by
    simp [observedNo, observedYes, complement, add_comm]
  have hn' : observedYes (complement t) = observedNo t := by
    simp [observedNo, observedYes, complement, add_comm]
  rw [peirce_eq_determinant (complement t) (hn' ▸ hn) (hy' ▸ hy),
    peirce_eq_determinant t hy hn, hy', hn', mul_comm (observedNo t)]
  simp [determinant, diagonal, offDiagonal, complement, mul_comm]

theorem heidke_eq_chance_adjusted_accuracy (t : Table) (ht : total t ≠ 0) :
    heidkeSkill t =
      (accuracy t - accuracy (independentCounts t)) / (1 - accuracy (independentCounts t)) := by
  have htotal : total (independentCounts t) = total t := by
    obtain ⟨hy, hn, _, _⟩ := independence_preserves_margins t ht
    rw [total, hy, hn, total]
  have hac : accuracy (independentCounts t) =
      (forecastYes t * observedYes t + forecastNo t * observedNo t) / total t ^ 2 := by
    rw [accuracy, htotal]
    simp only [independentCounts]
    rw [← add_div, div_div, pow_two]
  have hchance : 1 - accuracy (independentCounts t) =
      (observedYes t * forecastNo t + forecastYes t * observedNo t) / total t ^ 2 := by
    rw [hac]
    field_simp [ht]
    unfold total forecastYes forecastNo observedYes observedNo
    ring
  have hdiff : accuracy t - accuracy (independentCounts t) = 2 * determinant t / total t ^ 2 := by
    rw [hac, accuracy]
    field_simp [ht]
    unfold total forecastYes forecastNo observedYes observedNo determinant diagonal offDiagonal
    ring
  rw [hchance, hdiff, div_div_div_cancel_right₀ (pow_ne_zero _ ht), heidkeSkill]

/-- Normalized Pearson chi-square for nonzero margins. -/
theorem pearson_chi_square_normalized (t : Table) (ht : total t ≠ 0)
    (oy : observedYes t ≠ 0) (on : observedNo t ≠ 0)
    (fy : forecastYes t ≠ 0) (fn : forecastNo t ≠ 0) :
    pearsonChiSquare t / total t =
      determinant t ^ 2 / (observedYes t * observedNo t * forecastYes t * forecastNo t) := by
  have ha : t.hit - (independentCounts t).hit = determinant t / total t := by
    simp only [independentCounts]
    field_simp [ht]
    unfold total forecastYes observedYes observedNo determinant diagonal offDiagonal
    ring
  have hb : t.falseAlarm - (independentCounts t).falseAlarm = -determinant t / total t := by
    simp only [independentCounts]
    field_simp [ht]
    unfold total forecastYes observedYes observedNo determinant diagonal offDiagonal
    ring
  have hc : t.miss - (independentCounts t).miss = -determinant t / total t := by
    simp only [independentCounts]
    field_simp [ht]
    unfold total forecastNo observedYes observedNo determinant diagonal offDiagonal
    ring
  have hd : t.correctRejection - (independentCounts t).correctRejection =
      determinant t / total t := by
    simp only [independentCounts]
    field_simp [ht]
    unfold total forecastNo observedYes observedNo determinant diagonal offDiagonal
    ring
  unfold pearsonChiSquare
  dsimp only
  rw [ha, hb, hc, hd]
  simp only [independentCounts, div_pow, neg_sq]
  field_simp [ht, oy, on, fy, fn]
  unfold total forecastYes forecastNo observedYes observedNo
  ring

end

end GeoLean.Statistics.BinaryForecastScores

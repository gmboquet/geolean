import GeoLean.Statistics.BinaryForecastTable
import Mathlib.Data.Real.Sqrt

/-!
# Score intervals and first-order uncertainty for binary verification

The interval theorem inverts the binomial score inequality. The
log-odds variance identity is algebraic conditional on the multinomial
first-order count covariance. Sampling independence and coverage must
be established separately for an application.
-/

namespace GeoLean.Statistics.BinaryForecastUncertainty

open BinaryForecastTable

noncomputable section

def wilsonCenter (estimate critical size : ℝ) : ℝ :=
  estimate + critical ^ 2 / (2 * size)

def wilsonRadius (estimate critical size : ℝ) : ℝ :=
  critical * Real.sqrt ((estimate * (1 - estimate) + critical ^ 2 / (4 * size)) / size)

theorem wilson_bounds_iff_score (estimate critical size parameter : ℝ)
    (hest : 0 ≤ estimate) (hest' : estimate ≤ 1)
    (hz : 0 ≤ critical) (hn : 0 < size) :
    let a := 1 + critical ^ 2 / size
    let c := wilsonCenter estimate critical size
    let r := wilsonRadius estimate critical size
    ((c - r) / a ≤ parameter ∧ parameter ≤ (c + r) / a) ↔
      (parameter - estimate) ^ 2 ≤ critical ^ 2 * parameter * (1 - parameter) / size := by
  let a := 1 + critical ^ 2 / size
  let c := wilsonCenter estimate critical size
  let r := wilsonRadius estimate critical size
  have ha : 0 < a := add_pos_of_pos_of_nonneg (by norm_num) (div_nonneg (sq_nonneg _) hn.le)
  have hinner : 0 ≤ (estimate * (1 - estimate) + critical ^ 2 / (4 * size)) / size :=
    div_nonneg (add_nonneg (mul_nonneg hest (sub_nonneg.2 hest'))
      (div_nonneg (sq_nonneg _) (by positivity))) hn.le
  have hr : 0 ≤ r := mul_nonneg hz (Real.sqrt_nonneg _)
  have hrsq : r ^ 2 = critical ^ 2 * ((estimate * (1 - estimate) + critical ^ 2 / (4 * size)) / size) := by
    unfold r wilsonRadius
    rw [mul_pow, Real.sq_sqrt hinner]
  have hsplit : (a * parameter - c) ^ 2 - r ^ 2 =
      a * ((parameter - estimate) ^ 2 - critical ^ 2 * parameter * (1 - parameter) / size) := by
    rw [hrsq]
    unfold a c wilsonCenter
    field_simp [hn.ne']
    ring
  change ((c - r) / a ≤ parameter ∧ parameter ≤ (c + r) / a) ↔ _
  rw [div_le_iff₀ ha, le_div_iff₀ ha]
  have hbounds : (c - r ≤ parameter * a ∧ parameter * a ≤ c + r) ↔
      |a * parameter - c| ≤ r := by
    rw [abs_le, mul_comm a parameter]
    constructor <;> rintro ⟨hlo, hhi⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [hbounds]
  constructor
  · intro h
    have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, ← sub_nonpos, hsplit] at hs
    exact sub_nonpos.1 (nonpos_of_mul_nonpos_right hs ha)
  · intro h
    have hs := mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.2 h)
    rw [← hsplit, sub_nonpos, ← sq_abs] at hs
    exact le_of_sq_le_sq hs hr

def logOddsVariance (t : Table) : ℝ :=
  t.hit⁻¹ + t.falseAlarm⁻¹ + t.miss⁻¹ + t.correctRejection⁻¹

def effectiveCount (t : Table) : ℝ := (logOddsVariance t)⁻¹

/-- The signed log-odds derivatives cancel the rank-one term in the
multinomial count covariance. The resulting order is the sum of inverse
cell frequencies. This is a delta-method variance, not finite-sample coverage. -/
theorem log_odds_delta_variance (t : Table) (ha : t.hit ≠ 0) (hb : t.falseAlarm ≠ 0)
    (hc : t.miss ≠ 0) (hd : t.correctRejection ≠ 0) :
    let ga := t.hit⁻¹
    let gb := -t.falseAlarm⁻¹
    let gc := -t.miss⁻¹
    let gd := t.correctRejection⁻¹
    t.hit * ga ^ 2 + t.falseAlarm * gb ^ 2 + t.miss * gc ^ 2 + t.correctRejection * gd ^ 2 -
      (t.hit * ga + t.falseAlarm * gb + t.miss * gc + t.correctRejection * gd) ^ 2 / total t =
      logOddsVariance t := by
  dsimp only
  have ha' := mul_inv_cancel₀ ha
  have hb' := mul_inv_cancel₀ hb
  have hc' := mul_inv_cancel₀ hc
  have hd' := mul_inv_cancel₀ hd
  simp only [mul_neg, ha', hb', hc', hd', neg_sq]
  have hcancel : (1 + -1 + -1 + 1 : ℝ) ^ 2 / total t = 0 := by norm_num
  rw [hcancel, sub_zero]
  simp only [logOddsVariance, pow_two, ← mul_assoc, ha', hb', hc', hd', one_mul]

theorem effectiveCount_le_hit (t : Table) (ha : 0 < t.hit) (hb : 0 < t.falseAlarm)
    (hc : 0 < t.miss) (hd : 0 < t.correctRejection) :
    effectiveCount t ≤ t.hit := by
  have hpos : 0 < logOddsVariance t := by
    unfold logOddsVariance
    positivity
  have ha' : t.hit⁻¹ ≤ logOddsVariance t := by
    unfold logOddsVariance
    linarith [inv_nonneg.2 hb.le, inv_nonneg.2 hc.le, inv_nonneg.2 hd.le]
  have h := (inv_le_inv₀ hpos (inv_pos.2 ha)).2 ha'
  simpa [effectiveCount] using h

end

end GeoLean.Statistics.BinaryForecastUncertainty

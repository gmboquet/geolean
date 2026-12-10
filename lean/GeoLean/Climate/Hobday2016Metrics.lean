import GeoLean.Climate.Hobday2016Climatology
import GeoLean.Statistics.ForecastEfficiency

/-!
# Hobday et al. (2016), Table 2 heatwave metrics

An event is a finite, nonempty interval of daily samples. The daily
temperature anomaly uses the climatology of the corresponding day.
The exit-day sample is outside the interval. The printed rates and the
later archived midpoint-rate implementation have separate definitions.
-/

namespace GeoLean.Climate.Hobday2016Metrics

open GeoLean.Statistics.EmpiricalQuantile
open GeoLean.Statistics.ForecastEfficiency
open scoped BigOperators

variable {Day : Type*} [Fintype Day]

def anomaly (temperature climatology : Day → ℝ) (day : Day) : ℝ :=
  temperature day - climatology day

noncomputable def cumulative (values : Day → ℝ) : ℝ :=
  ∑ day, values day

/-- For a one-day sample interval the cumulative degree-days equal the
mean anomaly multiplied by the number of days. -/
theorem cumulative_eq_duration_mul_mean [Nonempty Day] (values : Day → ℝ) :
    cumulative values = (Fintype.card Day : ℝ) * mean values := by
  have hcard : (Fintype.card Day : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold cumulative mean
  rw [Fintype.expect_eq_sum_div_card, mul_comm, div_mul_cancel₀ _ hcard]

/-- The maximum is attained at a measurement day. -/
theorem peak_attained [Nonempty Day] (values : Day → ℝ) :
    ∃ peak : Day, ∀ day, values day ≤ values peak := by
  obtain ⟨peak, _, hpeak⟩ := Finset.exists_max_image Finset.univ values Finset.univ_nonempty
  exact ⟨peak, fun day => hpeak day (Finset.mem_univ day)⟩

theorem cumulative_abs_sub_le (values reference : Day → ℝ) {tolerance : ℝ}
    (h : ∀ day, |values day - reference day| ≤ tolerance) :
    |cumulative values - cumulative reference| ≤ (Fintype.card Day : ℝ) * tolerance := by
  unfold cumulative
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ day, |values day - reference day| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _day : Day, tolerance := Finset.sum_le_sum (fun day _ => h day)
    _ = _ := by simp

omit [Fintype Day] in
theorem peak_abs_sub_le (values reference : Day → ℝ) (peak peak' : Day) {tolerance : ℝ}
    (h : ∀ day, |values day - reference day| ≤ tolerance)
    (hpeak : ∀ day, values day ≤ values peak) (hpeak' : ∀ day, reference day ≤ reference peak') :
    |values peak - reference peak'| ≤ tolerance := by
  exact abs_le.2 ⟨by linarith [(abs_le.1 (h peak')).1, hpeak peak'],
    by linarith [(abs_le.1 (h peak)).2, hpeak' peak]⟩

/-- The primary duration, mean, cumulative and peak bounds for a common
event interval. The anomaly error includes observational and baseline error. -/
theorem primary_metrics_abs_sub_le [Nonempty Day]
    (temperature climatology temperature' climatology' : Day → ℝ) {obsError baseError : ℝ}
    (hobs : ∀ day, |temperature day - temperature' day| ≤ obsError)
    (hbase : ∀ day, |climatology day - climatology' day| ≤ baseError) :
    let a := anomaly temperature climatology
    let a' := anomaly temperature' climatology'
    |mean a - mean a'| ≤ obsError + baseError ∧
      |cumulative a - cumulative a'| ≤ (Fintype.card Day : ℝ) * (obsError + baseError) ∧
      (∃ peak peak', (∀ day, a day ≤ a peak) ∧ (∀ day, a' day ≤ a' peak') ∧
        |a peak - a' peak'| ≤ obsError + baseError) := by
  dsimp only
  have h day : |anomaly temperature climatology day - anomaly temperature' climatology' day| ≤
      obsError + baseError := by
    have ho := abs_le.1 (hobs day)
    have hb := abs_le.1 (hbase day)
    rw [anomaly, anomaly, abs_le]
    exact ⟨by linarith [ho.1, hb.2], by linarith [ho.2, hb.1]⟩
  obtain ⟨peak, hp⟩ := peak_attained (anomaly temperature climatology)
  obtain ⟨peak', hp'⟩ := peak_attained (anomaly temperature' climatology')
  exact ⟨mean_abs_sub_le _ _ h, cumulative_abs_sub_le _ _ h,
    peak, peak', hp, hp', peak_abs_sub_le _ _ peak peak' h hp hp'⟩

/-- Table 2 uses the full one-day offset to the sample immediately
outside the event. `peakOffset` is elapsed days from the in-event edge
towards the peak. -/
noncomputable def printedRate (peak outside peakOffset : ℝ) : ℝ :=
  (peak - outside) / (peakOffset + 1)

/-- Archived code uses the midpoint between the in-event and outside
samples, half a day away from the in-event edge. -/
noncomputable def midpointRate (peak edge outside peakOffset : ℝ) : ℝ :=
  (peak - (edge + outside) / 2) / (peakOffset + 1 / 2)

theorem rate_agreement_iff_affine {peak edge outside offset : ℝ} (h : 0 ≤ offset) :
    printedRate peak outside offset = midpointRate peak edge outside offset ↔
      edge - outside = printedRate peak outside offset := by
  have h₁ : offset + 1 ≠ 0 := by linarith
  have h₂ : offset + 1 / 2 ≠ 0 := by linarith
  unfold printedRate midpointRate
  constructor <;> intro he
  · field_simp [h₁, h₂] at he
    field_simp [h₁]
    nlinarith only [he]
  · field_simp [h₁] at he
    field_simp [h₁, h₂]
    nlinarith only [he]

/-- Equal dates and three well-defined anomalies can nevertheless yield
different printed and midpoint-onset rates. -/
theorem rate_counterexample :
    printedRate 4 0 1 = 2 ∧ midpointRate 4 1 0 1 = 7 / 3 := by
  norm_num [printedRate, midpointRate]

#print axioms cumulative_eq_duration_mul_mean
#print axioms peak_attained
#print axioms cumulative_abs_sub_le
#print axioms peak_abs_sub_le
#print axioms primary_metrics_abs_sub_le
#print axioms rate_agreement_iff_affine
#print axioms rate_counterexample

end GeoLean.Climate.Hobday2016Metrics

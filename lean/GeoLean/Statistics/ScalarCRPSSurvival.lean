import GeoLean.Statistics.ScalarCDFWeightedIntegral

/-!
# CRPS from the survival function above a lower support bound

The score above the cutoff is the integral of squared survival on the
upper half-line plus a finite interval correction. Below the cutoff it
is affine in the observation.
-/

namespace GeoLean.Statistics.ScalarCRPSSurvival

open MeasureTheory Set
open ContinuousRankedProbabilityScore (cdf score threshold)

noncomputable section

def survival (F : Measure ℝ) (x : ℝ) : ℝ := 1 - cdf F x

theorem score_eq_heaviside_at_observation (F : Measure ℝ) (y value : ℝ) :
    score F y = ∫ x, (cdf F x - (if x = y then value else threshold y x)) ^ 2 := by
  unfold score
  apply integral_congr_ae
  have hy : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ y := by
    simp [ae_iff]
  filter_upwards [hy] with x hx
  rw [if_neg hx]

theorem survival_integrableOn_Ico (F : Measure ℝ) [IsProbabilityMeasure F] (u y : ℝ) :
    IntegrableOn (survival F) (Ico u y) := by
  letI : IsFiniteMeasure (volume.restrict (Ico u y)) :=
    isFiniteMeasure_restrict.2 (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  have hm : Measurable (survival F) :=
    measurable_const.sub (ScalarCDFWeightedIntegral.cdf_measurable F)
  apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
  filter_upwards with x
  have h0 := ProbabilityTheory.cdf_nonneg F x
  have h1 := ProbabilityTheory.cdf_le_one F x
  rw [ProbabilityTheory.cdf_eq_real] at h0 h1
  change 0 ≤ cdf F x at h0
  change cdf F x ≤ 1 at h1
  rw [Real.norm_eq_abs, survival, abs_of_nonneg (sub_nonneg.mpr h1)]
  linarith

private theorem threshold_loss_of_threshold_le (F : Measure ℝ) {u y : ℝ}
    (hF : ∀ x < u, cdf F x = 0) (hy : u ≤ y)
    (x : ℝ) : (cdf F x - threshold y x) ^ 2 =
    (Ici u).indicator (fun x => survival F x ^ 2) x +
      (Ico u y).indicator (fun x => 1 - 2 * survival F x) x := by
  by_cases hu : u ≤ x
  · by_cases hx : y ≤ x
    · simp [hu, hx, threshold, survival]
      ring
    · simp [hu, hx, lt_of_not_ge hx, threshold, survival]
      ring
  · have hu' := lt_of_not_ge hu
    have hx : ¬ y ≤ x := not_le_of_gt (hu'.trans_le hy)
    simp [hu, hx, threshold, hF x hu']

private theorem threshold_loss_of_le_threshold (F : Measure ℝ) {u y : ℝ}
    (hF : ∀ x < u, cdf F x = 0) (hy : y ≤ u)
    (x : ℝ) : (cdf F x - threshold y x) ^ 2 =
    (Ici u).indicator (fun x => survival F x ^ 2) x +
      (Ico y u).indicator (fun _ => 1) x := by
  by_cases hu : u ≤ x
  · simp [hu, hy.trans hu, threshold, survival]
    ring
  · have hu' := lt_of_not_ge hu
    by_cases hx : y ≤ x <;> simp [hu, hu', hx, threshold, hF x hu']

private theorem integrable_on_interval (u y : ℝ) :
    IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ico u y) := by
  letI : IsFiniteMeasure (volume.restrict (Ico u y)) :=
    isFiniteMeasure_restrict.2 (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  exact integrable_const 1

/-- Above a lower support bound, only the upper square-survival integral governs finiteness. -/
theorem integrable_threshold_loss_iff (F : Measure ℝ) [IsProbabilityMeasure F] {u y : ℝ}
    (hF : ∀ x < u, cdf F x = 0) :
    Integrable (fun x => (cdf F x - threshold y x) ^ 2) ↔
      IntegrableOn (fun x => survival F x ^ 2) (Ioi u) := by
  have htail : Integrable ((Ici u).indicator (fun x => survival F x ^ 2)) ↔
      IntegrableOn (fun x => survival F x ^ 2) (Ioi u) :=
    (integrable_indicator_iff measurableSet_Ici).trans
      (integrableOn_congr_set_ae Ioi_ae_eq_Ici.symm)
  rcases le_total u y with hy | hy
  · have hC : IntegrableOn (fun x => 1 - 2 * survival F x) (Ico u y) :=
      (integrable_on_interval u y).sub ((survival_integrableOn_Ico F u y).const_mul 2)
    simp only [threshold_loss_of_threshold_le F hF hy]
    exact (integrable_add_iff_integrable_left'
      (hC.integrable_indicator measurableSet_Ico)).trans htail
  · simp only [threshold_loss_of_le_threshold F hF hy]
    exact (integrable_add_iff_integrable_left'
      ((integrable_on_interval y u).integrable_indicator measurableSet_Ico)).trans htail

theorem score_of_threshold_le (F : Measure ℝ) [IsProbabilityMeasure F] {u y : ℝ}
    (hF : ∀ x < u, cdf F x = 0) (hy : u ≤ y)
    (hS : IntegrableOn (fun x => survival F x ^ 2) (Ioi u)) :
    score F y = y - u - 2 * (∫ x in Ioc u y, survival F x) +
      ∫ x in Ioi u, survival F x ^ 2 := by
  have hsplit := threshold_loss_of_threshold_le F hF hy
  have hS' : IntegrableOn (fun x => survival F x ^ 2) (Ici u) :=
    (integrableOn_congr_set_ae Ioi_ae_eq_Ici).mp hS
  have h0 := integrable_on_interval u y
  have hlin := survival_integrableOn_Ico F u y
  have hC : IntegrableOn (fun x => 1 - 2 * survival F x) (Ico u y) :=
    h0.sub (hlin.const_mul 2)
  simp only [score, hsplit]
  rw [integral_add (hS'.integrable_indicator measurableSet_Ici)
      (hC.integrable_indicator measurableSet_Ico),
    integral_indicator measurableSet_Ici, integral_indicator measurableSet_Ico,
    integral_sub h0 (hlin.const_mul 2), integral_const_mul, setIntegral_const,
    smul_eq_mul, mul_one, Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hy),
    setIntegral_congr_set (Ioi_ae_eq_Ici (μ := volume)).symm,
    setIntegral_congr_set (Ico_ae_eq_Ioc (μ := volume))]
  ring

theorem score_of_le_threshold (F : Measure ℝ) {u y : ℝ}
    (hF : ∀ x < u, cdf F x = 0) (hy : y ≤ u)
    (hS : IntegrableOn (fun x => survival F x ^ 2) (Ioi u)) :
    score F y = u - y + ∫ x in Ioi u, survival F x ^ 2 := by
  have hsplit := threshold_loss_of_le_threshold F hF hy
  have hS' : IntegrableOn (fun x => survival F x ^ 2) (Ici u) :=
    (integrableOn_congr_set_ae Ioi_ae_eq_Ici).mp hS
  have h0 := integrable_on_interval y u
  simp only [score, hsplit]
  rw [integral_add (hS'.integrable_indicator measurableSet_Ici) (h0.integrable_indicator measurableSet_Ico),
    integral_indicator measurableSet_Ici, integral_indicator measurableSet_Ico, setIntegral_const,
    smul_eq_mul, mul_one, Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hy),
    setIntegral_congr_set (Ioi_ae_eq_Ici (μ := volume)).symm, add_comm]

end

end GeoLean.Statistics.ScalarCRPSSurvival

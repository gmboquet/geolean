import GeoLean.Statistics.ScalarCRPSSurvival
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# A second-moment bound on truncating scalar CRPS

Above the observation the integrand is squared survival. Markov's
inequality with the second moment bounds the omitted integral by
the squared second moment divided by three times the cubed cutoff.
-/

namespace GeoLean.Statistics.ScalarCRPSMomentTail

open MeasureTheory Set
open ContinuousRankedProbabilityScore (cdf score threshold)
open ScalarCRPSSurvival (survival)

noncomputable section

private theorem survival_eq_tail (F : Measure ℝ) [IsProbabilityMeasure F] (t : ℝ) :
    survival F t = F.real (Ioi t) := by
  rw [survival, cdf, ← compl_Iic, measureReal_compl measurableSet_Iic, measureReal_univ_eq_one]

theorem survival_le_second_moment (F : Measure ℝ) [IsProbabilityMeasure F]
    (hF : Integrable (fun x : ℝ => x ^ 2) F) {t : ℝ} (ht : 0 < t) :
    survival F t ≤ (∫ x, x ^ 2 ∂F) / t ^ 2 := by
  have hsub : Ioi t ⊆ {x : ℝ | t ^ 2 ≤ x ^ 2} := fun x hx => by
    exact pow_le_pow_left₀ ht.le hx.le 2
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all F (fun x => sq_nonneg x)) hF (t ^ 2)
  rw [survival_eq_tail, le_div_iff₀ (sq_pos_of_pos ht)]
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg t)).trans hmarkov

private theorem survival_square_le (F : Measure ℝ) [IsProbabilityMeasure F]
    (hF : Integrable (fun x : ℝ => x ^ 2) F) {t : ℝ} (ht : 0 < t) :
    survival F t ^ 2 ≤ (∫ x, x ^ 2 ∂F) ^ 2 * t ^ (-4 : ℝ) := by
  have h0 : 0 ≤ survival F t := by rw [survival_eq_tail]; exact measureReal_nonneg
  have h := pow_le_pow_left₀ h0 (survival_le_second_moment F hF ht) 2
  rw [div_pow] at h
  rw [Real.rpow_neg ht.le, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
  convert h using 1
  ring

private theorem survival_square_measurable (F : Measure ℝ) [IsProbabilityMeasure F] :
    Measurable (fun x => survival F x ^ 2) :=
  (measurable_const.sub (ScalarCDFWeightedIntegral.cdf_measurable F)).pow_const _

theorem integrable_square_survival_upper (F : Measure ℝ) [IsProbabilityMeasure F]
    (hF : Integrable (fun x : ℝ => x ^ 2) F) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun x => survival F x ^ 2) (Ioi T) := by
  have hb := (integrableOn_Ioi_rpow_of_lt (a := -4) (by norm_num) hT).const_mul
    ((∫ x, x ^ 2 ∂F) ^ 2)
  apply hb.mono' (survival_square_measurable F).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi T) measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact survival_square_le F hF (hT.trans hx)

theorem square_survival_tail_bound (F : Measure ℝ) [IsProbabilityMeasure F]
    (hF : Integrable (fun x : ℝ => x ^ 2) F) {T : ℝ} (hT : 0 < T) :
    (∫ x in Ioi T, survival F x ^ 2) ≤ (∫ x, x ^ 2 ∂F) ^ 2 / (3 * T ^ 3) := by
  have hb := (integrableOn_Ioi_rpow_of_lt (a := -4) (by norm_num) hT).const_mul
    ((∫ x, x ^ 2 ∂F) ^ 2)
  calc
    _ ≤ ∫ x in Ioi T, (∫ z, z ^ 2 ∂F) ^ 2 * x ^ (-4 : ℝ) :=
      setIntegral_mono_on (integrable_square_survival_upper F hF hT) hb measurableSet_Ioi
        (fun x hx => survival_square_le F hF (hT.trans hx))
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (a := -4) (by norm_num) hT]
      norm_num
      field_simp [hT.ne']

private theorem integrable_square_survival_nonnegative_upper (F : Measure ℝ)
    [IsProbabilityMeasure F] (hF : Integrable (fun x : ℝ => x ^ 2) F) :
    IntegrableOn (fun x => survival F x ^ 2) (Ioi (0 : ℝ)) := by
  have hbounded : IntegrableOn (fun x => survival F x ^ 2) (Ioc (0 : ℝ) 1) := by
    letI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
      isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    apply (integrable_const (1 : ℝ)).mono' (survival_square_measurable F).aestronglyMeasurable
    filter_upwards with x
    have h := measureReal_le_one (μ := F) (s := Ioi x)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), survival_eq_tail]
    exact pow_le_one₀ measureReal_nonneg h
  have h := hbounded.union (integrable_square_survival_upper F hF zero_lt_one)
  rwa [Ioc_union_Ioi_eq_Ioi zero_le_one] at h

theorem integrable_threshold_loss (F : Measure ℝ) [IsProbabilityMeasure F]
    (hF : Integrable (fun x : ℝ => x ^ 2) F) (hSupport : ∀ x < 0, cdf F x = 0)
    (y : ℝ) : Integrable (fun x => (cdf F x - threshold y x) ^ 2) :=
  (ScalarCRPSSurvival.integrable_threshold_loss_iff F (y := y) hSupport).mpr
    (integrable_square_survival_nonnegative_upper F hF)

theorem score_cutoff_error (F : Measure ℝ) [IsProbabilityMeasure F]
    (hF : Integrable (fun x : ℝ => x ^ 2) F) (hSupport : ∀ x < 0, cdf F x = 0)
    {T y : ℝ} (hT : 0 < T) (hy : y ≤ T) :
    let approximate := ∫ x in Iic T, (cdf F x - threshold y x) ^ 2
    0 ≤ score F y - approximate ∧
      score F y - approximate ≤ (∫ x, x ^ 2 ∂F) ^ 2 / (3 * T ^ 3) := by
  dsimp only
  have hi := integrable_threshold_loss F hF hSupport y
  have htail :
      (∫ x in Ioi T, (cdf F x - threshold y x) ^ 2) = ∫ x in Ioi T, survival F x ^ 2 := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    change (cdf F x - (if y ≤ x then 1 else 0)) ^ 2 = survival F x ^ 2
    rw [if_pos (hy.trans hx.le), survival]
    ring
  have hsplit := integral_add_compl (s := Iic T) measurableSet_Iic hi
  rw [compl_Iic, htail] at hsplit
  rw [score, ← hsplit, add_sub_cancel_left]
  exact ⟨setIntegral_nonneg measurableSet_Ioi (fun _ _ => sq_nonneg _),
    square_survival_tail_bound F hF hT⟩

end

end GeoLean.Statistics.ScalarCRPSMomentTail

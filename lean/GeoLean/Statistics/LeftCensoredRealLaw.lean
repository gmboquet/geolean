import GeoLean.Statistics.ContinuousRankedProbabilityScore
import Mathlib.MeasureTheory.Group.Integral

/-!
# Left censoring after a real-valued shift

Pushing forward by the positive part retains the upper tail and
concentrates all outcomes below the cutoff at zero. For a nonnegative
observation, the score discards the lower interval of the original
threshold integral after translating its observation.
-/

namespace GeoLean.Statistics.LeftCensoredRealLaw

open MeasureTheory Set
open ContinuousRankedProbabilityScore (cdf score threshold)

noncomputable section

def coordinate (δ x : ℝ) : ℝ := max 0 (x + δ)

def law (F : Measure ℝ) (δ : ℝ) : Measure ℝ := F.map (coordinate δ)

theorem coordinate_measurable (δ : ℝ) : Measurable (coordinate δ) :=
  measurable_const.max (measurable_id.add_const δ)

instance law_probability (F : Measure ℝ) [IsProbabilityMeasure F] (δ : ℝ) :
    IsProbabilityMeasure (law F δ) :=
  Measure.isProbabilityMeasure_map (coordinate_measurable δ).aemeasurable

theorem cdf_of_nonneg (F : Measure ℝ) (δ y : ℝ) (hy : 0 ≤ y) :
    cdf (law F δ) y = cdf F (y - δ) := by
  have h : coordinate δ ⁻¹' Iic y = Iic (y - δ) := by
    ext x
    change max 0 (x + δ) ≤ y ↔ x ≤ y - δ
    rw [max_le_iff, and_iff_right hy, le_sub_iff_add_le]
  simp only [cdf, Measure.real, law, Measure.map_apply (coordinate_measurable δ) measurableSet_Iic, h]

theorem cdf_of_neg (F : Measure ℝ) (δ y : ℝ) (hy : y < 0) :
    cdf (law F δ) y = 0 := by
  have h : coordinate δ ⁻¹' Iic y = ∅ := by
    ext x
    change max 0 (x + δ) ≤ y ↔ False
    simp [not_le.mpr hy]
  simp [cdf, Measure.real, law, Measure.map_apply (coordinate_measurable δ) measurableSet_Iic, h]

theorem mass_at_zero (F : Measure ℝ) (δ : ℝ) :
    (law F δ).real {0} = cdf F (-δ) := by
  have h : coordinate δ ⁻¹' {0} = Iic (-δ) := by
    ext x
    change max 0 (x + δ) = 0 ↔ x ≤ -δ
    constructor
    · intro hx
      have hle : x + δ ≤ 0 := hx ▸ le_max_right 0 (x + δ)
      linarith
    · intro hx
      exact max_eq_left (by linarith)
  simp only [cdf, Measure.real, law, Measure.map_apply (coordinate_measurable δ)
    (measurableSet_singleton _), h]

theorem score_of_nonnegative_observation (F : Measure ℝ) (δ y : ℝ) (hy : 0 ≤ y)
    (hi : Integrable (fun x => (cdf F x - threshold (y - δ) x) ^ 2)) :
    score (law F δ) y = score F (y - δ) - ∫ x in Iio (-δ), cdf F x ^ 2 := by
  let L := fun x => (cdf F x - threshold (y - δ) x) ^ 2
  have hcut : (fun x => (cdf (law F δ) x - threshold y x) ^ 2) =
      (fun x => ((Ici (-δ)).indicator L) (x + (-δ))) := by
    funext x
    by_cases hx : 0 ≤ x
    · have hmem : x + (-δ) ∈ Ici (-δ) := by change -δ ≤ x + (-δ); linarith
      have hstep : threshold y x = threshold (y - δ) (x + (-δ)) := by
        simp only [threshold, sub_eq_add_neg, add_le_add_iff_right]
      rw [cdf_of_nonneg F δ x hx, hstep, indicator_of_mem hmem]
      simp only [L, sub_eq_add_neg]
    · have hneg := lt_of_not_ge hx
      have hmem : x + (-δ) ∉ Ici (-δ) := by change ¬ -δ ≤ x + (-δ); linarith
      rw [cdf_of_neg F δ x hneg, indicator_of_notMem hmem,
        show threshold y x = 0 by simp [threshold, not_le.mpr (hneg.trans_le hy)]]
      norm_num
  have hlower : (∫ x in Iio (-δ), L x) = ∫ x in Iio (-δ), cdf F x ^ 2 := by
    apply setIntegral_congr_fun measurableSet_Iio
    intro x hx
    have hlt : x < y - δ := by linarith only [mem_Iio.mp hx, hy]
    simp only [L, threshold, if_neg (not_le.mpr hlt), sub_zero]
  rw [score, hcut, integral_add_right_eq_self, integral_indicator measurableSet_Ici,
    ← compl_Iio, setIntegral_compl measurableSet_Iio hi, hlower]
  rfl

end

end GeoLean.Statistics.LeftCensoredRealLaw

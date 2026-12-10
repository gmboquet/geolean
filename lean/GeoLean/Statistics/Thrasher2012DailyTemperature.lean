import GeoLean.Statistics.ExtremaRange
import GeoLean.Statistics.SeasonalTrainingWindow
import GeoLean.Statistics.FiniteRMSE

/-!
# Daily temperature correction in Thrasher et al. (2012)

The calibration described on pp. 3310–3311 uses matched complete
windows and the same-day observed quantile at a supplied source level.
The two coupled cases reconstruct one endpoint from the other and the
corrected range. The RMSE comparison uses the same validation record.
-/

namespace GeoLean.Statistics.Thrasher2012DailyTemperature

open ProbabilityTheory Set
open RealLawQuantile (quantile quantile_le_iff)
open ForecastEfficiency (mse)
open FiniteRMSE (rms)
open scoped BigOperators

structure DailyTemperatures where
  low : ℝ
  high : ℝ

def DailyTemperatures.range (d : DailyTemperatures) : ℝ := d.high - d.low

structure Levels where
  low : ℝ
  high : ℝ
  range : ℝ

structure InteriorLevels (levels : Levels) : Prop where
  low : levels.low ∈ Ioo (0 : ℝ) 1
  high : levels.high ∈ Ioo (0 : ℝ) 1
  range : levels.range ∈ Ioo (0 : ℝ) 1

abbrev TrainingSlot := SeasonalTrainingWindow.Slot 20 15

abbrev Training := TrainingSlot → DailyTemperatures

theorem training_count : Fintype.card TrainingSlot = 620 := by
  rw [SeasonalTrainingWindow.card_slot]

noncomputable section

/-- Interior evaluation with a right-inclusive empirical source CDF. -/
def empiricalLevels (model : Training) (raw : DailyTemperatures) : Levels where
  low := cdf (SeasonalTrainingWindow.law (fun i => (model i).low)) raw.low
  high := cdf (SeasonalTrainingWindow.law (fun i => (model i).high)) raw.high
  range := cdf (SeasonalTrainingWindow.law (fun i => (model i).range)) raw.range

theorem range_level_eq_fraction (model : Training) (raw : DailyTemperatures) :
    (empiricalLevels model raw).range =
      ((Finset.univ.filter fun i => (model i).range ≤ raw.range).card : ℝ) / 620 :=
  SeasonalTrainingWindow.cdf_eq_sample_fraction (by decide) _ _

def mapped (observations : Training) (levels : Levels) : DailyTemperatures :=
  ⟨quantile (SeasonalTrainingWindow.law (fun i => (observations i).low)) levels.low,
   quantile (SeasonalTrainingWindow.law (fun i => (observations i).high)) levels.high⟩

def mappedRange (observations : Training) (levels : Levels) : ℝ :=
  quantile (SeasonalTrainingWindow.law (fun i => (observations i).range)) levels.range

theorem mapped_thresholds (observations : Training) (levels : Levels)
    (h : InteriorLevels levels) (t : ℝ) :
    ((mapped observations levels).low ≤ t ↔
      levels.low ≤ cdf (SeasonalTrainingWindow.law (fun i => (observations i).low)) t) ∧
    ((mapped observations levels).high ≤ t ↔
      levels.high ≤ cdf (SeasonalTrainingWindow.law (fun i => (observations i).high)) t) ∧
    (mappedRange observations levels ≤ t ↔
      levels.range ≤ cdf (SeasonalTrainingWindow.law (fun i => (observations i).range)) t) :=
  ⟨quantile_le_iff _ _ h.low.1 h.low.2 t, quantile_le_iff _ _ h.high.1 h.high.2 t,
   quantile_le_iff _ _ h.range.1 h.range.2 t⟩

def caseTwo (observations : Training) (levels : Levels) : DailyTemperatures :=
  let endpoints := ExtremaRange.fromLower (mapped observations levels).low (mappedRange observations levels)
  ⟨endpoints.1, endpoints.2⟩

def caseThree (observations : Training) (levels : Levels) : DailyTemperatures :=
  let endpoints := ExtremaRange.fromUpper (mapped observations levels).high (mappedRange observations levels)
  ⟨endpoints.1, endpoints.2⟩

theorem mappedRange_nonneg (observations : Training) (levels : Levels)
    (hobs : ∀ i, (observations i).low ≤ (observations i).high)
    (hlevel : levels.range ∈ Ioo (0 : ℝ) 1) : 0 ≤ mappedRange observations levels :=
  SeasonalTrainingWindow.quantile_nonneg (by decide) _ (fun i => sub_nonneg.mpr (hobs i))
    hlevel.1 hlevel.2

theorem coupled_cases (observations : Training) (levels : Levels)
    (hobs : ∀ i, (observations i).low ≤ (observations i).high)
    (hlevel : levels.range ∈ Ioo (0 : ℝ) 1) :
    (caseTwo observations levels).low ≤ (caseTwo observations levels).high ∧
    (caseThree observations levels).low ≤ (caseThree observations levels).high ∧
    (caseTwo observations levels).range = mappedRange observations levels ∧
    (caseThree observations levels).range = mappedRange observations levels := by
  have hr := mappedRange_nonneg observations levels hobs hlevel
  exact ⟨(ExtremaRange.fromLower_ordered_iff _ _).2 hr,
    (ExtremaRange.fromUpper_ordered_iff _ _).2 hr, ExtremaRange.fromLower_range _ _,
    ExtremaRange.fromUpper_range _ _⟩

theorem printed_case_one_inversion :
    (DailyTemperatures.mk (19 / 10) (53 / 10)).range = 34 / 10 ∧
    (DailyTemperatures.mk (116 / 10) (61 / 10)).range = -(55 / 10) := by
  norm_num [DailyTemperatures.range]

variable {Index : Type*} [Fintype Index]

theorem caseThree_high_rmse_eq_caseOne (training : Index → Training) (levels : Index → Levels)
    (verification : Index → DailyTemperatures) :
    Real.sqrt (mse (fun i => (caseThree (training i) (levels i)).high) (fun i => (verification i).high)) =
      Real.sqrt (mse (fun i => (mapped (training i) (levels i)).high) (fun i => (verification i).high)) := rfl

theorem caseTwo_high_error (training : Training) (level : Levels) (verify : DailyTemperatures) :
    (caseTwo training level).high - verify.high =
      ((mapped training level).low - verify.low) + (mappedRange training level - verify.range) := by
  unfold caseTwo ExtremaRange.fromLower DailyTemperatures.range
  dsimp
  ring

theorem caseThree_low_error (training : Training) (level : Levels) (verify : DailyTemperatures) :
    (caseThree training level).low - verify.low =
      ((mapped training level).high - verify.high) - (mappedRange training level - verify.range) := by
  unfold caseThree ExtremaRange.fromUpper DailyTemperatures.range
  dsimp
  ring

theorem caseTwo_high_rmse_le (training : Index → Training) (levels : Index → Levels)
    (verification : Index → DailyTemperatures) :
    Real.sqrt (mse (fun i => (caseTwo (training i) (levels i)).high) (fun i => (verification i).high)) ≤
      Real.sqrt (mse (fun i => (mapped (training i) (levels i)).low) (fun i => (verification i).low)) +
      Real.sqrt (mse (fun i => mappedRange (training i) (levels i)) (fun i => (verification i).range)) := by
  simp_rw [FiniteRMSE.rmse_eq_rms, caseTwo_high_error]
  exact FiniteRMSE.rms_add_le _ _

theorem caseThree_low_rmse_le (training : Index → Training) (levels : Index → Levels)
    (verification : Index → DailyTemperatures) :
    Real.sqrt (mse (fun i => (caseThree (training i) (levels i)).low) (fun i => (verification i).low)) ≤
      Real.sqrt (mse (fun i => (mapped (training i) (levels i)).high) (fun i => (verification i).high)) +
      Real.sqrt (mse (fun i => mappedRange (training i) (levels i)) (fun i => (verification i).range)) := by
  simp_rw [FiniteRMSE.rmse_eq_rms, caseThree_low_error]
  exact FiniteRMSE.rms_sub_le _ _

theorem coupled_empirical_workflow (model observations : Training) (raw : DailyTemperatures)
    (hobs : ∀ i, (observations i).low ≤ (observations i).high)
    (hlevel : InteriorLevels (empiricalLevels model raw)) :
    let level := empiricalLevels model raw
    let c2 := caseTwo observations level
    let c3 := caseThree observations level
    Fintype.card TrainingSlot = 620 ∧
    level.range = ((Finset.univ.filter fun i => (model i).range ≤ raw.range).card : ℝ) / 620 ∧
    c2.low = (mapped observations level).low ∧ c3.high = (mapped observations level).high ∧
    c2.low ≤ c2.high ∧ c3.low ≤ c3.high ∧
    c2.range = mappedRange observations level ∧ c3.range = mappedRange observations level ∧
    ∀ t, (c2.low ≤ t ↔ level.low ≤ cdf (SeasonalTrainingWindow.law (fun i => (observations i).low)) t) ∧
      (c3.high ≤ t ↔ level.high ≤ cdf (SeasonalTrainingWindow.law (fun i => (observations i).high)) t) ∧
      (c3.range ≤ t ↔ level.range ≤ cdf (SeasonalTrainingWindow.law (fun i => (observations i).range)) t) := by
  obtain ⟨h2, h3, hr2, hr3⟩ := coupled_cases observations _ hobs hlevel.range
  refine ⟨training_count, range_level_eq_fraction model raw, rfl, rfl, h2, h3, hr2, hr3, fun t => ?_⟩
  rw [hr3]
  exact mapped_thresholds observations _ hlevel t

end

end GeoLean.Statistics.Thrasher2012DailyTemperature

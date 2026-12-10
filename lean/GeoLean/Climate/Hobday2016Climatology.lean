import GeoLean.Climate.Hobday2016Events
import GeoLean.Statistics.EmpiricalQuantile

/-!
# Hobday climatology and event stability

The printed 2016 definition pools an 11-day neighborhood in the reference
period and recommends an approximately 30-day smoother. The archived
software uses a 366-day calendar and a centered 31-day circular mean.
Calendar alignment, reference years, leap-day handling and matched
missing-value masks determine the pools supplied to the theorem.
-/

namespace GeoLean.Climate.Hobday2016Climatology

open GeoLean.Statistics.EmpiricalQuantile
open GeoLean.Climate.Hobday2016Events
open scoped BigOperators

abbrev SeasonDay := Fin 366

def smoothingDay (center : SeasonDay) (offset : Fin 31) : SeasonDay :=
  ⟨(center.val + (366 - 15) + offset.val) % 366, Nat.mod_lt _ (by decide)⟩

noncomputable def smoothSeason (v : SeasonDay → ℝ) (d : SeasonDay) : ℝ :=
  𝔼 offset : Fin 31, v (smoothingDay d offset)

theorem centered_smoothing_crosses_year :
    smoothingDay 0 0 = 351 ∧ smoothingDay 0 15 = 0 ∧ smoothingDay 365 30 = 14 := by
  decide

theorem smoothSeason_abs_sub_le (v w : SeasonDay → ℝ) {tolerance : ℝ}
    (h : ∀ d, |v d - w d| ≤ tolerance) (d : SeasonDay) :
    |smoothSeason v d - smoothSeason w d| ≤ tolerance :=
  mean_abs_sub_le _ _ (fun offset => h (smoothingDay d offset))

/-- The reference sample set at each day is fixed by preprocessing. A
matched-record error bound survives both the reference mean and the
interpolated 90th percentile, followed by circular smoothing. -/
theorem smoothed_reference_abs_sub_le {Pool : SeasonDay → Type*}
    [∀ d, Fintype (Pool d)] [∀ d, Nonempty (Pool d)]
    (sst sst' : (d : SeasonDay) → Pool d → ℝ)
    (threshold threshold' : SeasonDay → ℝ) {tolerance : ℝ}
    (h : ∀ d i, |sst d i - sst' d i| ≤ tolerance)
    (hq : ∀ d, IsTypeSevenQuantile (sst d) (9 / 10) (threshold d))
    (hq' : ∀ d, IsTypeSevenQuantile (sst' d) (9 / 10) (threshold' d))
    (d : SeasonDay) :
    |smoothSeason (fun day => 𝔼 i, sst day i) d -
        smoothSeason (fun day => 𝔼 i, sst' day i) d| ≤ tolerance ∧
      |smoothSeason threshold d - smoothSeason threshold' d| ≤ tolerance := by
  exact ⟨smoothSeason_abs_sub_le _ _ (fun day => mean_abs_sub_le _ _ (h day)) d,
    smoothSeason_abs_sub_le _ _
      (fun day => typeSevenQuantile_abs_sub_le (by norm_num) (hq day) (hq' day) (h day)) d⟩

/-- Strict threshold decisions are unchanged if their margins exceed
the total error budget for the two compared inputs. -/
theorem threshold_comparison_stable {sample sample' threshold threshold' obsError baseError : ℝ}
    (hs : |sample - sample'| ≤ obsError) (ht : |threshold - threshold'| ≤ baseError)
    (margin : obsError + baseError < |sample - threshold|) :
    threshold < sample ↔ threshold' < sample' := by
  have h := abs_le.1 hs
  have k := abs_le.1 ht
  by_cases above : threshold < sample
  · rw [abs_of_pos (sub_pos.2 above)] at margin
    have above' : threshold' < sample' := by linarith [h.2, k.1]
    simp [above, above']
  · rw [abs_of_nonpos (sub_nonpos.2 (le_of_not_gt above))] at margin
    have below' : ¬ threshold' < sample' := by linarith [h.1, k.2]
    simp [above, below']

/-- Equal decisions on each aligned day produce the same event windows,
including gap merging and boundary truncation. -/
theorem detector_stable {days : Nat} (sst sst' threshold threshold' : Fin days → ℝ)
    {obsError baseError : ℝ}
    (hs : ∀ d, |sst d - sst' d| ≤ obsError)
    (ht : ∀ d, |threshold d - threshold' d| ≤ baseError)
    (margin : ∀ d, obsError + baseError < |sst d - threshold d|) :
    detect (classifyExceedances (List.ofFn fun d => (sst d, threshold d))) =
      detect (classifyExceedances (List.ofFn fun d => (sst' d, threshold' d))) := by
  classical
  congr 1
  simp only [classifyExceedances, List.map_ofFn]
  congr 1
  funext d
  have h := threshold_comparison_stable (hs d) (ht d) (margin d)
  by_cases hd : threshold d < sst d
  · simp [hd, h.mp hd]
  · have hd' : ¬ threshold' d < sst' d := hd ∘ h.mpr
    simp [hd, hd']

#print axioms centered_smoothing_crosses_year
#print axioms smoothSeason_abs_sub_le
#print axioms smoothed_reference_abs_sub_le
#print axioms threshold_comparison_stable
#print axioms detector_stable

end GeoLean.Climate.Hobday2016Climatology

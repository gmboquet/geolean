import GeoLean.Climate.Hobday2018Categories

/-!
# RmarineHeatWaves 0.17.0 normalized intensity

The 2018 paper cites RmarineHeatWaves. The archived CRAN release
0.17.0 (2018-06-04) contains an unparenthesized expression for
`rel_thresh_norm`. R evaluates division before subtraction.
This version-specific result does not identify the paper's analysis build.
-/

namespace GeoLean.Climate.Hobday2018ArchivedR

open GeoLean.Statistics.NormalizedDeparture

noncomputable def releaseRelativeThreshold (sample mean threshold : ℝ) : ℝ :=
  sample - threshold / threshold - mean

noncomputable def intendedRelativeThreshold (sample mean threshold : ℝ) : ℝ :=
  (sample - threshold) / (threshold - mean)

theorem release_drops_threshold_scale (sample mean threshold : ℝ) (h : threshold ≠ 0) :
    releaseRelativeThreshold sample mean threshold = sample - mean - 1 := by
  rw [releaseRelativeThreshold, div_self h]
  ring

theorem intended_eq_departure_sub_one (sample mean threshold : ℝ) (hgap : mean < threshold) :
    intendedRelativeThreshold sample mean threshold = departure sample mean threshold - 1 := by
  have h := GeoLean.Climate.Hobday2018Categories.implementation_floor_argument
    sample mean threshold hgap
  unfold intendedRelativeThreshold
  linarith

/-- With 24 °C, 20 °C climatology and a 22 °C threshold there is one
threshold gap of excess. The archived R expression returns three. -/
theorem release_normalization_counterexample :
    releaseRelativeThreshold 24 20 22 = 3 ∧ intendedRelativeThreshold 24 20 22 = 1 := by
  norm_num [releaseRelativeThreshold, intendedRelativeThreshold]

#print axioms release_drops_threshold_scale
#print axioms intended_eq_departure_sub_one
#print axioms release_normalization_counterexample

end GeoLean.Climate.Hobday2018ArchivedR

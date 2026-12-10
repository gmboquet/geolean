import GeoLean.Climate.Hobday2016Metrics
import GeoLean.Climate.Hobday2018Categories
import GeoLean.Statistics.PrefixCumulative

/-!
# Event calculations in the heatwaveR 0.3.3 publication archive

Paper DOI `10.21105/joss.00821`, software DOI `10.5281/zenodo.1324309`.
These results use a fixed daily record with aligned temperature, seasonal
mean and percentile threshold. They distinguish versioned calculations from
the event theory cited by the article.
-/

namespace GeoLean.Climate.HeatwaveR2018Release

open GeoLean.Statistics.ThresholdRuns GeoLean.Statistics.PrefixCumulative
open GeoLean.Statistics.EmpiricalQuantile
open GeoLean.Climate.Hobday2016Metrics (midpointRate)

def direction (cold : Bool) (x : ℝ) : ℝ := if cold then -x else x

theorem cold_criterion (temperature threshold : ℝ) :
    direction true threshold < direction true temperature ↔ temperature < threshold := by
  simp [direction, neg_lt_neg_iff]

theorem cold_anomaly (temperature reference : ℝ) :
    direction true temperature - direction true reference = -(temperature - reference) := by
  simp [direction]
  ring

/-- The archived C++ interpolation agrees with type 7 when the sorted
window represents a complete sample pool and both ranks are in range. -/
theorem complete_pool_quantile {Index : Type*} [Fintype Index] (samples : Index → ℝ)
    (hsize : 1 < Fintype.card Index) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1)
    (lower upper : ℝ)
    (hlo : IsOrderStatistic samples ⌊typeSevenRank (Fintype.card Index) p⌋₊ lower)
    (hhi : IsOrderStatistic samples (⌊typeSevenRank (Fintype.card Index) p⌋₊ + 1) upper) :
    IsTypeSevenQuantile samples p
      (interpolate (typeSevenRank (Fintype.card Index) p -
        ⌊typeSevenRank (Fintype.card Index) p⌋₊) lower upper) := by
  let last := Fintype.card Index - 1
  let rank := typeSevenRank (Fintype.card Index) p
  have hlast : 0 < (last : ℝ) := by
    exact_mod_cast (show 0 < last by dsimp [last]; omega)
  have hrank : rank < last := by
    simpa [rank, typeSevenRank, last] using mul_lt_mul_of_pos_left hp₁ hlast
  have hnonneg : 0 ≤ rank := mul_nonneg (le_of_lt hlast) hp₀
  have hfloor : ⌊rank⌋₊ < last := (Nat.floor_lt hnonneg).2 hrank
  have hmin : min (⌊rank⌋₊ + 1) last = ⌊rank⌋₊ + 1 := min_eq_left (by omega)
  exact ⟨lower, upper, hlo, hmin.symm ▸ hhi, rfl⟩

def windowContains (day : Nat) (window : Window) : Bool :=
  decide (window.start ≤ day ∧ day < window.stop)

/-- `proto_event.R` labels every short false run of the duration mask.
The two boundaries use the same rule as internal gaps. -/
def archivedEventMask (minimum gap : Nat) (join : Bool) (qualifies : List Bool) : Option (List Bool) :=
  let cores := (exceedanceRuns qualifies).filter fun run => minimum ≤ run.duration
  if cores.isEmpty then none else
    let durationMask := (List.range qualifies.length).map fun day => cores.any (windowContains day)
    let gaps := (exceedanceRuns (durationMask.map Bool.not)).filter fun run => run.duration ≤ gap
    let marked := if join then cores ++ gaps else cores
    some ((List.range qualifies.length).map fun day => marked.any (windowContains day))

def archivedEventWindows (minimum gap : Nat) (join : Bool) (qualifies : List Bool) :
    Option (List Window) := (archivedEventMask minimum gap join qualifies).map exceedanceRuns

/-- The source fills both ends of this record. The cited Hobday workflow
keeps only the five qualifying days because neither boundary is between runs. -/
theorem boundary_gap_counterexample :
    let qualifies := List.replicate 2 false ++ List.replicate 5 true ++ List.replicate 2 false
    archivedEventWindows 5 2 true qualifies = some [⟨0, 9⟩] ∧
      GeoLean.Climate.Hobday2016Events.detect qualifies = [⟨2, 7⟩] := by
  decide

theorem no_qualified_run :
    archivedEventWindows 5 2 true [true, true, false, true, true, true, false] = none ∧
      GeoLean.Climate.Hobday2016Events.detect [true, true, false, true, true, true, false] = [] := by
  decide

/-- The core filter is run before gap filling. An actual internal gap in
this example gives the same half-open window in both descriptions. -/
theorem internal_gap_example :
    let qualifies := List.replicate 3 false ++ List.replicate 5 true ++ List.replicate 2 false ++
      List.replicate 5 true ++ List.replicate 3 false
    archivedEventWindows 5 2 true qualifies = some [⟨3, 15⟩] ∧
      GeoLean.Climate.Hobday2016Events.detect qualifies = [⟨3, 15⟩] := by
  decide

/-- `detect_event.R` subtracts the midpoint anomaly and uses a half-day
offset from the in-event edge. -/
theorem archived_rate_eq_midpoint (peak edge outsideTemperature outsideMean offset : ℝ) :
    (peak - (1 / 2) * (edge + outsideTemperature - outsideMean)) / (offset + 1 / 2) =
      midpointRate peak edge (outsideTemperature - outsideMean) offset := by
  unfold midpointRate
  congr 1
  ring

/-- The warm event has two well-qualified runs with a cold two-day gap.
The reported cumulative values in the archive are maxima of prefix sums. -/
theorem cumulative_intensity_counterexamples :
    let anomalies : List ℤ := List.replicate 5 3 ++ [-12, -12] ++ List.replicate 5 3
    let aboveThreshold := anomalies.map (fun value => value - 2)
    maxRunningTotal anomalies = some 15 ∧ anomalies.sum = 6 ∧
      maxRunningTotal aboveThreshold = some 5 ∧ aboveThreshold.sum = -18 := by
  decide

/-- When the exact percentage is below half a percentage point, every
nearest integer has value zero. The argument avoids any rounding tie. -/
theorem small_percentage_rounds_to_zero {percentage : ℝ} {rounded : ℤ}
    (hnonneg : 0 ≤ percentage) (hs : percentage < 1 / 2)
    (hround : |(rounded : ℝ) - percentage| ≤ 1 / 2) : rounded = 0 := by
  have hlo : (-1 : ℝ) < (rounded : ℝ) := by linarith [(abs_le.mp hround).1]
  have hhi : (rounded : ℝ) < 1 := by linarith [(abs_le.mp hround).2]
  have hl : (-1 : ℤ) < rounded := by exact_mod_cast hlo
  have hh : rounded < (1 : ℤ) := by exact_mod_cast hhi
  omega

/-- `category.R` decides the event's category from rounded percentages.
One extreme day in 201 days supplies an exact example where that day
disappears from the reported extreme fraction. -/
theorem rare_extreme_lost_by_rounding (rounded : ℤ)
    (hround : |(rounded : ℝ) - 100 / 201| ≤ 1 / 2) : rounded = 0 :=
  small_percentage_rounds_to_zero (by norm_num) (by norm_num) hround

/-- The archive counts a day at exactly four gaps as extreme. Figure 2
and Table 2 of the cited 2018 definition use the strict upper cutoff. -/
theorem inclusive_four_counterexample (ties : GeoLean.Climate.Hobday2018Categories.TiePolicy) :
    GeoLean.Climate.Hobday2018Categories.dailyCategory ties 4 = some .severe ∧
      (20 + 4 * (22 - 20) : ℝ) ≤ 28 := by
  exact ⟨(GeoLean.Climate.Hobday2018Categories.four_times_boundary_discrepancy ties).1, by norm_num⟩

end GeoLean.Climate.HeatwaveR2018Release

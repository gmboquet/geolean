import GeoLean.Statistics.ForecastEfficiency

/-!
# Benchmark comparison in forecast component space

KGE compares a squared Euclidean distance with the squared benchmark
radius. NSE compares centered variance and squared mean bias with twice
the covariance, all expressed in observation units.
-/

namespace GeoLean.Statistics.ScoreBenchmarkContours

open ForecastEfficiency

theorem kge_gt_one_sub_sqrt_iff (r a b radiusSquared : ℝ) (h : 0 < radiusSquared) :
    1 - Real.sqrt radiusSquared < kgeComponents r a b ↔
      (r - 1)^2 + (a - 1)^2 + (b - 1)^2 < radiusSquared := by
  unfold kgeComponents
  rw [sub_lt_sub_iff_left, Real.sqrt_lt_sqrt_iff_of_pos h]

theorem kge_eq_one_sub_sqrt_iff (r a b radiusSquared : ℝ) (h : 0 ≤ radiusSquared) :
    kgeComponents r a b = 1 - Real.sqrt radiusSquared ↔
      (r - 1)^2 + (a - 1)^2 + (b - 1)^2 = radiusSquared := by
  unfold kgeComponents
  constructor
  · intro equalScore
    have equalRadius :
        Real.sqrt ((r - 1)^2 + (a - 1)^2 + (b - 1)^2) = Real.sqrt radiusSquared := by
      linarith
    calc
      _ = Real.sqrt ((r - 1)^2 + (a - 1)^2 + (b - 1)^2) ^ 2 :=
        (Real.sq_sqrt (by positivity)).symm
      _ = Real.sqrt radiusSquared ^ 2 := by rw [equalRadius]
      _ = radiusSquared := Real.sq_sqrt h
  · intro hRadius
    rw [hRadius]

theorem nse_gt_mean_benchmark_iff (r a b cv : ℝ) :
    0 < 2 * a * r - a^2 - (b - 1)^2 / cv^2 ↔
      a^2 + (b - 1)^2 / cv^2 < 2 * a * r := by
  constructor <;> intro h <;> linarith

theorem nse_eq_mean_benchmark_iff_of_positive_variability (r a b cv : ℝ) (ha : 0 < a) :
    2 * a * r - a^2 - (b - 1)^2 / cv^2 = 0 ↔
      r = (a^2 + (b - 1)^2 / cv^2) / (2 * a) := by
  rw [eq_div_iff (by positivity : (2 : ℝ) * a ≠ 0)]
  constructor <;> intro h <;> nlinarith only [h]

#print axioms kge_gt_one_sub_sqrt_iff
#print axioms kge_eq_one_sub_sqrt_iff
#print axioms nse_gt_mean_benchmark_iff
#print axioms nse_eq_mean_benchmark_iff_of_positive_variability

end GeoLean.Statistics.ScoreBenchmarkContours

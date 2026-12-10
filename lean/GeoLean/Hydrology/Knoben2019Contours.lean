import GeoLean.Hydrology.Knoben2019Efficiency
import GeoLean.Statistics.ScoreBenchmarkContours

/-!
# Benchmark contours in Knoben, Freer and Woods (2019)

Appendix A evaluates Eq. (A1) and KGE at component tuples with positive
observation CV. Section 3.1 and Fig. S1 compare the two mean-flow
benchmarks. The contours hold for any tuple in the sampled domain.
-/

namespace GeoLean.Hydrology.Knoben2019Contours

open GeoLean.Statistics.ForecastEfficiency GeoLean.Statistics.ScoreBenchmarkContours
open GeoLean.Hydrology.Knoben2019Efficiency

theorem mean_flow_benchmark_regions (r a b cv : ℝ) :
    (0 < appendixNse r a b cv ↔ a^2 + (b - 1)^2 / cv^2 < 2 * a * r) ∧
    (1 - Real.sqrt 2 < kgeComponents r a b ↔
      (r - 1)^2 + (a - 1)^2 + (b - 1)^2 < 2) :=
  ⟨nse_gt_mean_benchmark_iff r a b cv, kge_gt_one_sub_sqrt_iff r a b 2 (by norm_num)⟩

theorem mean_flow_benchmark_contours (r a b cv : ℝ) (ha : 0 < a) :
    (appendixNse r a b cv = 0 ↔ r = (a^2 + (b - 1)^2 / cv^2) / (2 * a)) ∧
    (kgeComponents r a b = 1 - Real.sqrt 2 ↔ (r - 1)^2 + (a - 1)^2 + (b - 1)^2 = 2) :=
  ⟨nse_eq_mean_benchmark_iff_of_positive_variability r a b cv ha,
    kge_eq_one_sub_sqrt_iff r a b 2 (by norm_num)⟩

theorem mean_flow_nse_contour_at_zero_variability (r b cv : ℝ) (hcv : 0 < cv) :
    appendixNse r 0 b cv = 0 ↔ b = 1 := by
  simp [appendixNse, hcv.ne', sub_eq_zero]

#print axioms mean_flow_benchmark_regions
#print axioms mean_flow_benchmark_contours
#print axioms mean_flow_nse_contour_at_zero_variability

end GeoLean.Hydrology.Knoben2019Contours

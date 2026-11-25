import GeoLean.FEM.RefinementEnclosure
import RefinedQoICoverage

namespace RefinedQoIExactPositive

open GeoLean.FEM.RefinementEnclosure
open GeoLean.RefinedQoICoverageFixture
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open private GeoLean.RefinedQoICoverageFixture.trace GeoLean.RefinedQoICoverageFixture.law
  from RefinedQoICoverage

private noncomputable abbrev trace := GeoLean.RefinedQoICoverageFixture.trace
private noncomputable abbrev law := GeoLean.RefinedQoICoverageFixture.law

private def covered (world : Bool) : Prop :=
  trace.target world ∈ Set.Icc (trace.reported world - ((3 / 4 : ℚ) : ℝ))
    (trace.reported world + ((3 / 4 : ℚ) : ℝ))

theorem exact_interval_event : {world | covered world} = {false} := by
  have projection (world : Bool) : covered world ↔ trace.CoveredAt world := by
    unfold covered
    rw [reported_interval_iff trace world, exact_refined_and_total_radii.2]
  ext world
  cases world
  · simp [projection, reported_worlds_remain_distinguishable.1]
  · simp [projection, reported_worlds_remain_distinguishable.2]

theorem exact_same_law_probability : law.measure.real {world | covered world} = (1 / 2 : ℝ) := by
  rw [exact_interval_event]
  have mass : law.measure {false} = (1 / 2 : ℝ≥0∞) := by
    simp [law, GeoLean.RefinedQoICoverageFixture.law, Measure.add_apply, Measure.smul_apply, Set.indicator]
  rw [measureReal_def, mass]
  norm_num [ENNReal.toReal_div]

#print axioms exact_interval_event
#print axioms exact_same_law_probability

end RefinedQoIExactPositive

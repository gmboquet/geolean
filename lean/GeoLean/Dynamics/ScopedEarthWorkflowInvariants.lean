import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact algebraic invariants for two bounded Earth-science workflows.

The first is a two-cell periodic finite-volume inventory update, as a small
formal control for the AI150 shallow-water component. The second is a weighted
seasonal mean, as used by the U101 atmospheric-electricity aggregation.
Neither theorem identifies arbitrary floating-point outputs with these exact
updates or establishes empirical field validity. -/

namespace GeoLean.Dynamics.ScopedEarthWorkflowInvariants

/-- A two-cell periodic update with oppositely oriented shared face fluxes. -/
def periodicTwoCellStep (left right fluxLR fluxRL stepOverWidth : ℚ) : ℚ × ℚ :=
  (left - stepOverWidth * (fluxLR - fluxRL),
   right - stepOverWidth * (fluxRL - fluxLR))

/-- All internal fluxes cancel in the total water inventory. -/
theorem periodic_two_cell_mass (left right fluxLR fluxRL stepOverWidth : ℚ) :
    (periodicTwoCellStep left right fluxLR fluxRL stepOverWidth).1 +
      (periodicTwoCellStep left right fluxLR fluxRL stepOverWidth).2 =
    left + right := by
  unfold periodicTwoCellStep
  ring

/-- The rational weighted mean of two observed seasonal groups. -/
def twoGroupMean (first second firstCount secondCount : ℚ) : ℚ :=
  (firstCount * first + secondCount * second) / (firstCount + secondCount)

/-- The reported weighted mean preserves the exact weighted total. -/
theorem two_group_weighted_total
    (first second firstCount secondCount : ℚ)
    (nonzero : firstCount + secondCount ≠ 0) :
    twoGroupMean first second firstCount secondCount * (firstCount + secondCount) =
      firstCount * first + secondCount * second := by
  unfold twoGroupMean
  field_simp

/-- Scaling all observation counts equally leaves the weighted mean fixed. -/
theorem two_group_uniform_count_scaling
    (first second firstCount secondCount factor : ℚ)
    (factorNonzero : factor ≠ 0)
    (totalNonzero : firstCount + secondCount ≠ 0) :
    twoGroupMean first second (factor * firstCount) (factor * secondCount) =
      twoGroupMean first second firstCount secondCount := by
  unfold twoGroupMean
  field_simp

/-- A finite roster of monthly means and observation counts. -/
def monthlyWeightedTotal (months : List (ℚ × ℚ)) : ℚ :=
  (months.map fun item => item.1 * item.2).sum

def monthlyCount (months : List (ℚ × ℚ)) : ℚ :=
  (months.map Prod.snd).sum

def monthlyWeightedMean (months : List (ℚ × ℚ)) : ℚ :=
  monthlyWeightedTotal months / monthlyCount months

/-- Exact aggregation preserves the total over any finite month roster. -/
theorem monthly_weighted_total
    (months : List (ℚ × ℚ))
    (nonzero : monthlyCount months ≠ 0) :
    monthlyWeightedMean months * monthlyCount months =
      monthlyWeightedTotal months := by
  unfold monthlyWeightedMean
  field_simp

#print axioms periodic_two_cell_mass
#print axioms two_group_weighted_total
#print axioms two_group_uniform_count_scaling
#print axioms monthly_weighted_total

end GeoLean.Dynamics.ScopedEarthWorkflowInvariants

import TimeGeologySupport

/-! A single reported modern carbon value from the interior is substituted for
the value at the first original vertex. It is individually feasible in the
same cell, but it does not share the reported vertex's dated coordinates. -/
namespace GeoLean.TimeGeologyControl

open Coupling.TimeGeology TimeGeologyFixture

def substituted : Snapshot :=
  let (coordinates, ages, durations, inherited, modern) := baselineFirst
  let (burial, _, drySediment) := modern
  (coordinates, ages, durations, inherited, (burial, 153, drySediment))

def mixedReport : List Snapshot := [substituted, baselineSecond, baselineThird]

theorem single_mixed_coordinate_refused : accepts baseline vertices mixedReport = false := by
  decide +kernel

set_option synthInstance.maxSize 256 in
/-- The substituted complete snapshot is outside the rightful joint cell even
though 153 is the valid modern carbon value at the accepted interior point. -/
theorem mixed_snapshot_outside_joint_hull :
    substituted ∉ convexHull ℚ {snapshot | snapshot ∈ baselineReport} := by
  intro membership
  obtain ⟨point, _, projected⟩ := (accepted_support baseline_receipt).2.2.2.1 _ membership
  have coordinates : point = ((0, 1) : Point) := congrArg Prod.fst projected
  have mismatched : baseline.project ((0, 1) : Point) ≠ substituted := by decide +kernel
  exact mismatched (coordinates ▸ projected)

#print axioms single_mixed_coordinate_refused
#print axioms mixed_snapshot_outside_joint_hull

end GeoLean.TimeGeologyControl

import GeoLean.Coupling.TimeGeology

/-! Exact rational fixture for one source history and separately selected
modern continuation. The baseline and changed source use the same support,
older date, reference, and rates. Only the younger affine intercept changes. -/
namespace GeoLean.TimeGeologyFixture

open Coupling.TimeGeology

def depositionAge (intercept slope : ℚ) : Field :=
  AffineMap.const ℚ Point intercept + slope • (AffineMap.snd : Field)

def baseline : Model where
  older := depositionAge 20 2
  younger := depositionAge 10 1
  referenceAge := -5
  burial := ⟨1, 2, 1⟩
  carbon := ⟨100, 3, 1⟩
  drySediment := ⟨15, 4, -1 / 2⟩

def changed : Model := { baseline with younger := depositionAge 12 1 }

def vertices : List Point := [(0, 1), (1, 3), (1, 1)]

def baselineFirst : Snapshot :=
  ((0, 1), (22, 11), (11, 16), (23, 133, 59), (39, 149, 51))

def baselineSecond : Snapshot :=
  ((1, 3), (26, 13), (13, 18), (27, 139, 67), (45, 157, 58))

def baselineThird : Snapshot :=
  ((1, 1), (22, 11), (11, 16), (23, 133, 59), (39, 149, 51))

def baselineReport : List Snapshot := [baselineFirst, baselineSecond, baselineThird]

def changedReport : List Snapshot :=
  [((0, 1), (22, 13), (9, 18), (19, 127, 51), (37, 145, 42)),
   ((1, 3), (26, 15), (11, 20), (23, 133, 59), (43, 153, 49)),
   ((1, 1), (22, 13), (9, 18), (19, 127, 51), (37, 145, 42))]

def middle : Snapshot :=
  ((1 / 2, 2), (24, 12), (12, 17), (25, 136, 63), (42, 153, 109 / 2))

theorem baseline_receipt : accepts baseline vertices baselineReport = true := by decide +kernel

theorem changed_receipt : accepts changed vertices changedReport = true := by decide +kernel

set_option synthInstance.maxSize 256 in
/-- The independently calculated joint interior projection is on the same
source cell. The result uses both retained source coordinates. -/
theorem interior_snapshot : middle ∈ convexHull ℚ {snapshot | snapshot ∈ baselineReport} := by
  have left : (0, 1) ∈ ({point | point ∈ vertices} : Set Point) := by decide
  have right : (1, 3) ∈ ({point | point ∈ vertices} : Set Point) := by decide
  have sourceSegment := segment_subset_convexHull (𝕜 := ℚ) left right
  have sourceMiddle : ((1 / 2, 2) : Point) ∈ convexHull ℚ {point | point ∈ vertices} := by
    apply sourceSegment
    exact ⟨1 / 2, 1 / 2, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  rw [(accepted_support baseline_receipt).2.2.1, ← support_exact]
  exact ⟨(1 / 2, 2), sourceMiddle, by decide +kernel⟩

theorem fixed_law_carbon_change (point : Point) :
    changed.carbon.present changed.duration changed.continuation point -
      baseline.carbon.present baseline.duration baseline.continuation point = -4 := by
  calc
    _ = (baseline.carbon.modernRate - baseline.carbon.historicalRate) *
          (changed.younger point - baseline.younger point) :=
      QuantityLaw.modern_change baseline.carbon baseline.older baseline.younger changed.younger
        baseline.referenceAge point
    _ = -4 := by
      simp [baseline, changed, depositionAge]
      ring

#print axioms baseline_receipt
#print axioms changed_receipt
#print axioms interior_snapshot
#print axioms fixed_law_carbon_change

end GeoLean.TimeGeologyFixture

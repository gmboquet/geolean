import GeoLean.ReservoirFormation.R03.ChargeOrder

namespace GeoLean.ChargeOrderFixture

open GeoLean.ReservoirFormation.R03.ChargeOrder

-- The fixture fixes all five ages on each of two common coordinate endpoints.
def original : Selection where
  origins := {
    chronologicalMap := ⟨"sha256:f1c75456065733a5fed38008260e3353a55fe3952531e845ff4effae326f9c7b", 116⟩
    eventDefinitions := ⟨"sha256:74b3b3300b58962d9700f9b56b0831b64aefb92416dde58db01131d2ea16981f", 114⟩
    originalCell := ⟨"sha256:be9e313826e46c0d327c65b02d2b68f08b145f5ddd6a897d2d6d1774275ff3eb", 135⟩
    jointVertices := ⟨"sha256:e17bf75762c04e19a5eaf91d2cc891a1dea6335e07fb9fd3eb6720315e23c6cc", 408⟩
    report := ⟨"sha256:9d63ff3d66a6431ccc8eb9cdad9ff93e7cd9d58849ff536368f8e3192f0f0bc8", 411⟩
    cell := "synthetic-cell"
    epoch := "synthetic-geological-reference"
  }
  first := { coordinate := 2, ages := { depositionAge := 130, trapAge := 90, sealAge := 80, chargeAge := 75, checkpointAge := 20 } }
  last := { coordinate := 6, ages := { depositionAge := 110, trapAge := 72, sealAge := 90, chargeAge := 70, checkpointAge := 15 } }
  report := { trapGap := ⟨2, 15⟩, sealGap := ⟨5, 20⟩ }

theorem exact_joint_cell_admitted : (check original original).isSome = true := by
  decide +kernel

theorem exact_shared_midpoint :
    original.position 4 = 1 / 2 ∧
    original.agesAt 4 =
      { depositionAge := 120, trapAge := 81, sealAge := 85, chargeAge := 145 / 2, checkpointAge := 35 / 2 } := by
  decide +kernel

theorem exact_distinct_gap_bounds_and_crossed_marginal_extrema :
    original.report.trapGap = ⟨2, 15⟩ ∧ original.report.sealGap = ⟨5, 20⟩ ∧
      original.last.ages.trapAge < original.first.ages.chargeAge ∧
      original.first.ages.sealAge < original.first.ages.trapAge ∧
      original.last.ages.trapAge < original.last.ages.sealAge := by
  decide +kernel

#print axioms exact_joint_cell_admitted
#print axioms exact_shared_midpoint
#print axioms exact_distinct_gap_bounds_and_crossed_marginal_extrema

end GeoLean.ChargeOrderFixture

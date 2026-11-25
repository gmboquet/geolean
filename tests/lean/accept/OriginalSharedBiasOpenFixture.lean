import GeoLean.Validation.SharedBiasReportDecision
import SharedBiasSource

namespace GeoLean.OriginalSharedBiasOpenFixture

open GeoLean.Validation
open SharedBiasOriginals (ReadingPins)
open SharedBiasSource (Bounds)
open SharedSystematicConsistency (Reading realBand)
open private GeoLean.SharedBiasSourceFixture.unresolvedInput
  GeoLean.SharedBiasSourceFixture.unresolvedSelection GeoLean.SharedBiasSourceFixture.pins
  GeoLean.SharedBiasSourceFixture.limits GeoLean.SharedBiasSourceFixture.touchingReading1
  GeoLean.SharedBiasSourceFixture.touchingReading2 GeoLean.SharedBiasSourceFixture.touchingRegistration
  GeoLean.SharedBiasSourceFixture.unavailableRegistration from SharedBiasSource

private def exactOpenProjection : Bool :=
  let input := GeoLean.SharedBiasSourceFixture.unresolvedInput
  let selection := GeoLean.SharedBiasSourceFixture.unresolvedSelection
  match SharedBiasSource.replay input (GeoLean.SharedBiasSourceFixture.pins input) selection
      GeoLean.SharedBiasSourceFixture.limits 256 with
  | .error _ => false
  | .ok checked =>
      match checked.report.val.worlds with
      | [complete, unresolved] =>
          let touching := GeoLean.SharedBiasSourceFixture.touchingRegistration
          let unavailable := GeoLean.SharedBiasSourceFixture.unavailableRegistration
          decide (checked.report.val.decision = .openOutcome ∧
            complete.world = touching.selection.scope.world ∧ complete.outcome = .conditionalCompatible ∧
            complete.missing = [] ∧ complete.bounds.map Bounds.band = some ((1, 1) : ℚ × ℚ) ∧
            complete.bounds.map Bounds.lowerSource =
              some GeoLean.SharedBiasSourceFixture.touchingReading1.observation.measured ∧
            complete.bounds.map Bounds.upperSource =
              some GeoLean.SharedBiasSourceFixture.touchingReading2.observation.measured ∧
            unresolved.world = unavailable.selection.scope.world ∧ unresolved.outcome = .openOutcome ∧
            unresolved.bounds = none ∧ unresolved.missing = unavailable.selection.readings.map ReadingPins.observed)
      | _ => false

#guard exactOpenProjection

private def lower : Reading := ⟨10, (11, 12), (0, 0)⟩
private def upper : Reading := ⟨10, (10, 11), (0, 0)⟩

theorem touching_originals_admit_exactly_one_bias (bias : ℝ) :
    (lower.Supports bias ∧ upper.Supports bias) ↔ bias = 1 := by
  constructor
  · rintro ⟨left, right⟩
    exact GeoLean.SharedBiasSourceFixture.touching_readings_force_exact_bias left right
  · rintro rfl
    exact ⟨(Reading.permitted_iff (by decide +kernel) 1).mp (by norm_num [lower, Reading.permitted, realBand]),
      (Reading.permitted_iff (by decide +kernel) 1).mp (by norm_num [upper, Reading.permitted, realBand])⟩

#print axioms touching_originals_admit_exactly_one_bias

end GeoLean.OriginalSharedBiasOpenFixture

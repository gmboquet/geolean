import GeoLean.Validation.PilotAssayCalibration

namespace GeoLean.LatePilotAssayCalibrationFixture

open GeoLean.Validation.PilotAssayCalibration
open GeoLean.Validation.SharedBiasOriginals (Document)
open GeoLean.Wire (Limits)
open GeoLean.Wire.Fields (decodeBytes)

set_option maxRecDepth 10000

private def limits : Limits := {bytes := 4096}

private def plan : Document :=
  ⟨(include_str "../../fixtures/pilot_assay_calibration/plan.json").toUTF8.data.toList,
    ⟨"sha256:df53b12e59c59a97e3fe5bbd820c545cf320296ca72fb1a3638bf2b3693973d9", 875⟩⟩

private def late : Document :=
  ⟨(include_str "../../fixtures/pilot_assay_calibration/late-nondetect.json").toUTF8.data.toList,
    ⟨"sha256:182ab600ab4904adf863156d71dde8ccb0f640046064ff46ce4dcd3fe44f1bf9", 901⟩⟩

theorem late_original_keeps_acquisition :
    (decodeBytes decodeReading late.contents limits).map
      (fun original => (original.acquiredAt, original.availableAt)) = some (110, 121) := by
  decide +kernel

private def refusal : Option Refusal :=
  match check plan.measured late.measured plan late limits with
  | .error failure => some failure
  | .ok _ => none

theorem late_result_unavailable_by_cutoff : refusal = some .unavailable := by
  decide +kernel

#print axioms late_original_keeps_acquisition
#print axioms late_result_unavailable_by_cutoff

end GeoLean.LatePilotAssayCalibrationFixture

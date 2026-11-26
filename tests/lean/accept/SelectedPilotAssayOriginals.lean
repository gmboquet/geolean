import GeoLean.Validation.PilotAssayCalibration

namespace GeoLean.SelectedPilotAssayOriginalsFixture

open GeoLean.Validation.PilotAssayCalibration
open GeoLean.Validation.SharedBiasOriginals (Document)
open GeoLean.Wire (Limits)

set_option maxRecDepth 12000

private def limits : Limits := {bytes := 4096}

-- Exact input bytes from the registered timely and late development controls.
private def plan : Document :=
  ⟨(include_str "../../fixtures/pilot_assay_calibration/plan.json").toUTF8.data.toList,
    ⟨"sha256:df53b12e59c59a97e3fe5bbd820c545cf320296ca72fb1a3638bf2b3693973d9", 875⟩⟩

private def reading : Document :=
  ⟨(include_str "../../fixtures/pilot_assay_calibration/nondetect.json").toUTF8.data.toList,
    ⟨"sha256:ae759de5127c12f42060d5bb612866a651de191455dd1439f7615f2f4fc071d4", 901⟩⟩

private def late : Document :=
  ⟨(include_str "../../fixtures/pilot_assay_calibration/late-nondetect.json").toUTF8.data.toList,
    ⟨"sha256:182ab600ab4904adf863156d71dde8ccb0f640046064ff46ce4dcd3fe44f1bf9", 901⟩⟩

private def specimen : Document :=
  ⟨(include_str "../../fixtures/pilot_assay_calibration/specimen.json").toUTF8.data.toList,
    ⟨"sha256:07aa976bcde54dc02930fb355e9c7e8cc302195d93841f01cf2f77afacdda154", 52⟩⟩

private def support : Document :=
  ⟨(include_str "../../fixtures/pilot_assay_calibration/support.json").toUTF8.data.toList,
    ⟨"sha256:5d6112965a35a4918747d0a845dcca835527639cd75868dea4e6c8f9dfa31172", 80⟩⟩

private def analyte : Document :=
  ⟨(include_str "../../fixtures/pilot_assay_calibration/analyte.json").toUTF8.data.toList,
    ⟨"sha256:30c3b533ce2af1f580a4d31d6be20f591bdb88934b74fda8efde408c070642ce", 55⟩⟩

private def instrument : Document :=
  ⟨(include_str "../../fixtures/pilot_endpoint_risk/instrument-bloom.json").toUTF8.data.toList,
    ⟨"sha256:982d3855e6fc6ae9d40760256f002b17228b64d6afe8b17da34a197c279ca55b", 49⟩⟩

private def calibration : Document :=
  ⟨(include_str "../../fixtures/pilot_assay_calibration/calibration.json").toUTF8.data.toList,
    ⟨"sha256:e51f7bbae875c2f2ac06896f1b8f7cdc61a2b562288e7186f5576eb28f4adee2", 112⟩⟩

private def clock : Document :=
  ⟨(include_str "../../fixtures/pilot_assay_calibration/clock.json").toUTF8.data.toList,
    ⟨"sha256:ef83a45676f17a3d7f3c3c1fa596a9fb962c4a6990733d259c38915f9ee4deac", 61⟩⟩

private def selection : Document := ⟨r#"{"format":"scicert-pilot-toxin-assay-request/1","plan":{"bytes":875,"sha256":"sha256:df53b12e59c59a97e3fe5bbd820c545cf320296ca72fb1a3638bf2b3693973d9"},"reading":{"bytes":901,"sha256":"sha256:ae759de5127c12f42060d5bb612866a651de191455dd1439f7615f2f4fc071d4"}}"#.toUTF8.data.toList,
  ⟨"sha256:9167cf9c1ddb2d8422ade869915a3731a69612407be624043dac60fef33ac0dd", 259⟩⟩

private def lateSelection : Document := ⟨r#"{"format":"scicert-pilot-toxin-assay-request/1","plan":{"bytes":875,"sha256":"sha256:df53b12e59c59a97e3fe5bbd820c545cf320296ca72fb1a3638bf2b3693973d9"},"reading":{"bytes":901,"sha256":"sha256:182ab600ab4904adf863156d71dde8ccb0f640046064ff46ce4dcd3fe44f1bf9"}}"#.toUTF8.data.toList,
  ⟨"sha256:6386b6ae706424dd21d93d248e3cec450d1cea0d71d49bf616cb50131056c111", 259⟩⟩

private def originals : ScopeOriginals := ⟨specimen, support, analyte, instrument, calibration, clock⟩

private def received := checkSelected selection.measured selection plan reading originals limits

theorem selected_nondetect :
    received.toOption.map (fun result => (result.nondetect.plan.val.band, result.nondetect.plan.val.decision)) =
      some ((0, 1 / 8), .within) := by
  decide +kernel

private def refusal {α} : Except Refusal α → Option Refusal
  | .ok _ => none
  | .error reason => some reason

theorem selected_late_release :
    refusal (checkSelected lateSelection.measured lateSelection plan late originals limits) = some .unavailable := by
  decide +kernel

theorem changed_scope_role :
    refusal (checkSelected selection.measured selection plan reading
      {originals with calibration := {calibration with contents := []}} limits) = some .scopeOriginalMismatch := by
  decide +kernel

theorem aliased_scope_roles :
    refusal (checkSelected selection.measured selection plan reading
      {originals with calibration := instrument} limits) = some .roleAlias := by
  decide +kernel

theorem changed_selection_bytes :
    refusal (checkSelected selection.measured {selection with contents := []} plan reading originals limits) =
      some .selectionOriginalMismatch := by
  decide +kernel

#print axioms selected_nondetect
#print axioms selected_late_release
#print axioms changed_scope_role
#print axioms aliased_scope_roles
#print axioms changed_selection_bytes

end GeoLean.SelectedPilotAssayOriginalsFixture

import GeoLean.Validation.MeasurementCovarianceBinding

namespace GeoLean.MeasurementCovarianceBindingFixture

open GeoLean.Wire
open GeoLean.Validation.QuantitativeValidationSource (Definiteness)
open GeoLean.Validation.SharedBiasOriginals (Document)

open GeoLean.Validation.MeasurementCovarianceBinding

set_option maxRecDepth 12000

private def limits : Limits := {bytes := 65536}
private def raw := (include_str "../../fixtures/quantitative_covariance/assessment.json").toUTF8.data.toList

-- The assessment's role digests are fixture labels. This tests decoded frame
-- claims and classifiers. Original payload receipt tests use measured roles below.
private def fitted : Frame :=
  ⟨⟨"sha256:60da7e729a4582c5779ffa5271d6640291552460ccbfef5ebf45a158364812f3", 0⟩,
   ⟨"sha256:393f2e5238839a9e14d1ce25c60a8bade7519bae86f24e71fa771adaee3f228b", 0⟩,
   ⟨"sha256:62000035f82c78d60bea7b09e20466131bdc195c2574b5a8803bfb7f73388e7d", 0⟩, List.replicate 7 0⟩

private def heldOut : Frame :=
  ⟨⟨"sha256:6282f7863477e589a17b6788936c2d0f686fa1d9dfa1ac4081148e8abc6b1852", 0⟩,
   ⟨"sha256:a6cf36086e90cbbc4981f5b10afd9926aa76d4f6a88638a63e9005b1e6dff0cc", 0⟩,
   ⟨"sha256:c0e7e668522f0945a2e254b12c15be9544c6d995e9f3f16f752aee16597bfdba", 0⟩, List.replicate 7 0⟩

private def expected : Selection :=
  ⟨⟨"sha256:73fe90773374d10a1a401b8ff199d2afed51104fdec579f625a5d30fcb9d6b94", 2057⟩, fitted, heldOut⟩

private def classification (selected : Selection) : Option (Definiteness × Definiteness) :=
  (Fields.decodeBytes (decodeFrame selected) raw limits).map fun checked =>
    (checked.packet.calibration.covariance.definiteness, checked.packet.validation.covariance.definiteness)

theorem ordered_frame_classifications :
    classification expected = some (.positiveDefinite, .positiveSemidefiniteSingular) := by
  decide +kernel

theorem changing_operator_refuses :
    classification {expected with validation := {heldOut with operator := fitted.operator}} = none := by
  decide +kernel

theorem changing_calibration_refuses :
    classification {expected with validation := {heldOut with calibration := fitted.calibration}} = none := by
  decide +kernel

theorem changing_unit_refuses :
    classification {expected with validation := {heldOut with unit := 1 :: List.replicate 6 0}} = none := by
  decide +kernel


-- These independent toy attachments have actual measured byte identities.
private def fit_obs : Document :=
  ⟨"{\"synthetic_covariance_role\":\"fit_obs\"}".toUTF8.data.toList, ⟨"sha256:c05ca820f787df9bd67ca179f58b933d93b93ff3dbae0b52c1c78a20ea7914cc", 39⟩⟩

private def fit_operator : Document :=
  ⟨"{\"synthetic_covariance_role\":\"fit_operator\"}".toUTF8.data.toList, ⟨"sha256:bc375a142129680468d7a1c8bce7ab8765f0faa461a4a7dd0aad42c4bddf6a28", 44⟩⟩

private def fit_calibration : Document :=
  ⟨"{\"synthetic_covariance_role\":\"fit_calibration\"}".toUTF8.data.toList, ⟨"sha256:c259d59eeb0c1745eb0bd2a19aed895b7f97721a022257beaddb964ef64d98db", 47⟩⟩

private def fitOriginals : FrameOriginals :=
  ⟨fit_obs, fit_operator, fit_calibration⟩

private def fitFrame : Frame :=
  ⟨fit_obs.measured, fit_operator.measured, fit_calibration.measured, List.replicate 7 0⟩

private def held_obs : Document :=
  ⟨"{\"synthetic_covariance_role\":\"held_obs\"}".toUTF8.data.toList, ⟨"sha256:02f50aa56e14934e3e41753aab157c0187756e3c6a08a1b2592f92712ed2ec09", 40⟩⟩

private def held_operator : Document :=
  ⟨"{\"synthetic_covariance_role\":\"held_operator\"}".toUTF8.data.toList, ⟨"sha256:3f875a0bb3760df13b82834d9631d878353435e9be29bb7c54d2e41a1243103d", 45⟩⟩

private def held_calibration : Document :=
  ⟨"{\"synthetic_covariance_role\":\"held_calibration\"}".toUTF8.data.toList, ⟨"sha256:13e68b1f668b2ee07241f81cdee6eb9f1da239d212384a8bd5365f2955d66d57", 48⟩⟩

private def heldOriginals : FrameOriginals :=
  ⟨held_obs, held_operator, held_calibration⟩

private def heldFrame : Frame :=
  ⟨held_obs.measured, held_operator.measured, held_calibration.measured, List.replicate 7 0⟩

private def measured : Document :=
  ⟨(include_str "../../fixtures/quantitative_covariance/measured-role-assessment.json").toUTF8.data.toList,
    ⟨"sha256:5e0a965544ca516cf31197dfd2829f654f5f4581a4b8beca8292fd2b4f74e16b", 2057⟩⟩

private def measuredSelection : Selection := ⟨measured.measured, fitFrame, heldFrame⟩

theorem measured_roles_accept :
    (checkOriginal measuredSelection measured fitOriginals heldOriginals limits).isSome = true := by
  decide +kernel

theorem changed_original_refuses :
    (checkOriginal measuredSelection measured fitOriginals
      {heldOriginals with operator := {held_operator with contents := []}} limits).isNone = true := by
  decide +kernel

#print axioms ordered_frame_classifications
#print axioms changing_operator_refuses
#print axioms changing_calibration_refuses
#print axioms changing_unit_refuses
#print axioms measured_roles_accept
#print axioms changed_original_refuses

end GeoLean.MeasurementCovarianceBindingFixture

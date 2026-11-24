import GeoLean.Validation.PilotAssayCalibration

namespace GeoLean.PilotAssayCalibrationFixture

open GeoLean.Validation.PilotAssayCalibration
open GeoLean.Validation.SharedBiasOriginals (Document)
open GeoLean.Wire (Limits)
open Set

private def limits : Limits := {bytes := 4096}

private def plan : Document :=
  ⟨(include_str "../../fixtures/pilot_assay_calibration/plan.json").toUTF8.data.toList,
    ⟨"sha256:df53b12e59c59a97e3fe5bbd820c545cf320296ca72fb1a3638bf2b3693973d9", 875⟩⟩

private def reading : Document :=
  ⟨(include_str "../../fixtures/pilot_assay_calibration/nondetect.json").toUTF8.data.toList,
    ⟨"sha256:ae759de5127c12f42060d5bb612866a651de191455dd1439f7615f2f4fc071d4", 901⟩⟩

private def checked := check plan.measured reading.measured plan reading limits

private def projection : Option ((ℚ × ℚ) × Decision × (ℕ × ℕ)) :=
  checked.toOption.map fun accepted =>
    (accepted.plan.val.band, accepted.plan.val.decision, (accepted.reading.val.acquiredAt, accepted.reading.val.availableAt))

theorem original_nondetect_within : projection = some ((0, 1 / 8), .within, (110, 115)) := by
  decide +kernel

attribute [local irreducible] checked

theorem original_physical_concentration_enclosed
    (accepted : Checked plan.measured reading.measured plan reading limits)
    (replayed : checked = .ok accepted) {concentration residual : ℝ}
    (fits : Fits accepted.plan.val accepted.reading.val concentration residual) :
    concentration ∈ Icc (0 : ℝ) (1 / 8) := by
  have focused := original_nondetect_within
  unfold projection at focused
  rw [replayed] at focused
  have band : accepted.plan.val.band = (0, 1 / 8) :=
    congrArg Prod.fst (Option.some.inj focused)
  have enclosed := accepted.concentration_in_band fits
  rw [band] at enclosed
  simpa using enclosed

#print axioms original_nondetect_within
#print axioms original_physical_concentration_enclosed

end GeoLean.PilotAssayCalibrationFixture

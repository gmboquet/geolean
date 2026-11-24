import GeoLean.Statistics.JointProxyStudySource

namespace GeoLean.JointProxyMissingReadingNegativeFixture

open GeoLean.Statistics.JointProxyInference
open GeoLean.Statistics.JointProxyStudySource
open GeoLean.Wire

private def requestText := include_str "../../fixtures/joint_proxy_study/shared-request.json"
private def originalReportText := include_str "../../fixtures/joint_proxy_study/shared-report.json"
private def changedReportText :=
  include_str "../../fixtures/joint_proxy_study/shared-report-missing-band-narrowed.json"
private def raw (text : String) := text.toUTF8.data.toList
private def limits : Limits := {bytes := 16384}

private def refusal (report : String) : Option Failure :=
  match replay (raw requestText) (raw report) limits with
  | .error reason => some reason
  | .ok _ => none

#guard refusal originalReportText == none
#guard refusal changedReportText == some .projectionsMismatch

theorem missing_reading_retains_affine_age_image (transfer : Transfer) :
    transfer.project .missing = .closed transfer.ageImage := by
  have ordered : transfer.ageImage.Ordered := by
    unfold Band.Ordered Transfer.ageImage
    exact min_le_max
  change (if transfer.ageImage.Ordered then Projection.closed transfer.ageImage else Projection.empty) = _
  rw [if_pos ordered]

private def referenceTransfer : Transfer := ⟨⟨0, 1⟩, 1, -1 / 2, 1 / 20, 1 / 20, 1 / 40, 0⟩

theorem original_missing_reading_excludes_narrowed_band :
    referenceTransfer.project .missing ≠ .closed ⟨0, 1 / 2⟩ := by
  rw [missing_reading_retains_affine_age_image]
  decide +kernel

#print axioms missing_reading_retains_affine_age_image
#print axioms original_missing_reading_excludes_narrowed_band

end GeoLean.JointProxyMissingReadingNegativeFixture

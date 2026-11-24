import GeoLean.Coupling.WaterCarbonFeedbackOriginals

namespace GeoLean.WaterCarbonFeedbackOriginalsFixture

open GeoLean.Coupling.WaterCarbonFeedback
open GeoLean.Coupling.WaterCarbonFeedbackOriginals
open GeoLean.Wire

set_option maxRecDepth 50000
set_option maxHeartbeats 12000000

private def selection : Original :=
  ⟨"sha256:32450e3130890af6cd181fbd4e7f751f8e8f7ed5a80674d0ffa3e18474bfc0f8", (include_str "../../../fixtures/water_carbon_feedback/selection.json").toUTF8.data.toList⟩

private def measurement : Original :=
  ⟨"sha256:269de4c203dd99b0da046ed23c824c77314fdba46deb25e7526de8699ff03d4f", (include_str "../../../fixtures/water_carbon_feedback/measurement.json").toUTF8.data.toList⟩

private def changedEpisode : Original :=
  ⟨"sha256:df00399c9af07ae6b81732c7cdd2ddd045fc597de845bdc400d1645dfd19c95a", (include_str "../../../fixtures/water_carbon_feedback/changed-episode.json").toUTF8.data.toList⟩

private def changedWorksheet : Original :=
  ⟨"sha256:5d92faa315a903f52a28bccc686c8ca962265be328ec04a5c00288e21214ba68", (include_str "../../../fixtures/water_carbon_feedback/changed-worksheet.json").toUTF8.data.toList⟩

private def changedBasis : Original :=
  ⟨"sha256:aafc824f3a3bc5e2bfd89f0bbea46515239693657a6340a695b1548b3311eb24", (include_str "../../../fixtures/water_carbon_feedback/changed-basis.json").toUTF8.data.toList⟩

private def approved : Approved :=
  { selection := selection.measuredDigest
    measurement := measurement.measuredDigest
    protocol := "sha256:8dbe05441f246ac62b249d46d0e6ca3260eabb1a106ad75c04a7b0f42ff9e9a4"
    series := "sha256:907e96811d2d9a0619c728342e6910f2528a8426a1c34e091b8206c5d53a8616"
    procedure := "sha256:77be48c83e5da4af3e0119199eac8cbe2e5708daf499df909853fbc06bc3aa62"
    worksheet := "sha256:28c16c16931437efe9d7d7ee64707661abf1ef10a4fc72793f7c2c694929a14f"
    observer := "synthetic-reviewer"
    basis := [("sensor", "sha256:5d6efe23a6e0189e8f3649a0c3298d97d26edeb64e08e166c44a76668a453433"), ("drift", "sha256:726cc986b69f92d408c44e4583392236253bf29bf3a0e74a522fb93105f0ddf7")] }

private def limits : Limits := { bytes := 8192, depth := 12, nodes := 1024, stringChars := 256 }

private def evaluated := check approved selection measurement limits

theorem original_pair_admitted : evaluated.toOption.isSome = true := by
  decide +kernel

private def checked := evaluated.toOption.get original_pair_admitted

private def sensor : Fin approved.basis.length := ⟨0, by decide +kernel⟩
private def drift : Fin approved.basis.length := ⟨1, by decide +kernel⟩

theorem original_pair_projects_exact_decision :
    checked.projected.initial.baselineControlled = (10, 10) ∧
    checked.projected.initial.changedControlled = (12, 12) ∧
    checked.projected.baseline.loading sensor = 4 ∧ checked.projected.changed.loading sensor = 4 ∧
    checked.projected.baseline.loading drift = 7 ∧ checked.projected.changed.loading drift = 5 ∧
    checked.projected.observed = (1, 8) ∧
    responseDecision checked.projected.initial (checked.projected.criteria 10 7)
      checked.projected.observed 4 (some (4, 5)) = .within := by
  decide +kernel

private def pairMismatch : Except Failure α → Bool
  | .error .pairMismatch => true
  | _ => false

theorem newly_measured_foreign_episode_refused :
    pairMismatch (check {approved with measurement := changedEpisode.measuredDigest}
      selection changedEpisode limits) = true := by
  decide +kernel

theorem newly_measured_foreign_worksheet_refused :
    pairMismatch (check {approved with measurement := changedWorksheet.measuredDigest}
      selection changedWorksheet limits) = true := by
  decide +kernel

theorem newly_measured_foreign_calibration_refused :
    pairMismatch (check {approved with selection := changedBasis.measuredDigest}
      changedBasis measurement limits) = true := by
  decide +kernel

#print axioms GeoLean.Coupling.WaterCarbonFeedbackOriginals.Checked.originals
#print axioms GeoLean.Coupling.WaterCarbonFeedbackOriginals.Checked.observation_sound
#print axioms original_pair_admitted
#print axioms original_pair_projects_exact_decision
#print axioms newly_measured_foreign_episode_refused
#print axioms newly_measured_foreign_worksheet_refused
#print axioms newly_measured_foreign_calibration_refused

end GeoLean.WaterCarbonFeedbackOriginalsFixture

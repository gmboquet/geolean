import GeoLean.RiverFormation.R03.MigrationPublication

open GeoLean.RiverFormation.R03.MigrationGate
open GeoLean.RiverFormation.R03.MigrationOriginals
open GeoLean.RiverFormation.R03.MigrationReceipt
open GeoLean.RiverFormation.R03.MigrationPublication

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def original (digest text : String) : Original :=
  ⟨digest, text.toList.map (fun c => UInt8.ofNat c.toNat)⟩

private def documents : Documents := {
  request := original "sha256:8b0e642d3089f5914ea8f8b0613c2f562bd75b3152694ae503ff262d2bfdcfe4"
    (include_str "../../fixtures/river_r03_migration_originals/request.json")
  chart := original "sha256:7007f21ffa262574b4787fb2d0ae5162e74e88574e85b98ca9b78e622b8e6f95"
    (include_str "../../fixtures/river_r03_migration_originals/chart.json")
  baseline := original "sha256:3d2f7194b7c34cdab873640ee9d98a1378a85241d4e0d51c310c7aa2446d34f5"
    (include_str "../../fixtures/river_r03_migration_originals/baseline.json")
  forecast := original "sha256:6c9007b4da7629bb06dbd838cd13609215aa5ac48be285f5f848cf850adcc99c"
    (include_str "../../fixtures/river_r03_migration_originals/forecast.json")
  followup := original "sha256:b8c10f4d387880b5000d524c1a727d4af61ff694a645f34f0e74144b36d714d1"
    (include_str "../../fixtures/river_r03_migration_originals/followup.json")
}

private def archive := "sha256:e8e82aa6e591b4ea4ca31c5f37f97dd704444b2aef1b4ca98cd4874831c87811"

private def comparison := original "sha256:8d0698d9babeb41f25faa5986f6343d16b04e84ce9a1df2a5fd0fff000ba9688"
  (include_str "../../fixtures/river_r03_migration_originals/comparison.json")

private def shifted := original "sha256:437691c350fdba263efc0bb10787b86778188028243074616fcd10bb6fd85e53"
  (include_str "../../fixtures/river_r03_migration_originals/comparison-shifted.json")

private def omitted := original "sha256:c9f7bc78fc9ce1d2580f362e9c6a143f7073949cafcc2a6b602dfec1cc84d7dd"
  (include_str "../../fixtures/river_r03_migration_originals/comparison-omission.json")

theorem riverR03_replays_complete_comparison_receipt :
    (replay documents documents.pins archive comparison comparison.measuredDigest {}).isSome = true := by
  decide +kernel

theorem riverR03_rejects_changed_exact_bound :
    (replay documents documents.pins archive shifted shifted.measuredDigest {}).isSome = false := by
  decide +kernel

theorem riverR03_rejects_omission_of_unresolved_gate :
    (replay documents documents.pins archive omitted omitted.measuredDigest {}).isSome = false := by
  decide +kernel

theorem riverR03_rejects_unselected_receipt :
    (replay documents documents.pins archive comparison omitted.measuredDigest {}).isSome = false := by
  decide +kernel

theorem riverR03_checks_exact_and_enclosing_metric_lengths :
    checkedLength ⟨(0, 0), (3/7, 4/7)⟩ = some ⟨5/7, 5/7⟩ ∧
      checkedLength ⟨(0, 0), (1, 1)⟩ = some ⟨1414213/1000000, 707107/500000⟩ ∧
      checkedLength ⟨(0, 0), (0, 0)⟩ = none := by
  decide +kernel

private def row : GateRow := ⟨"bend", ⟨(0, 0), (10, 0)⟩, 20, 1/10, 1/20⟩
private def before : Band := ⟨7/4, 9/4⟩
private def predicted : Band := ⟨23/4, 25/4⟩
private def after : Band := ⟨27/4, 29/4⟩

theorem riverR03_distinguishes_overlap_unsupported_and_adverse :
    status (some (metrics row before predicted after)) = .within ∧
      status (some (metrics row after predicted after)) = .overlap ∧
      (metrics row after predicted after).relative = none ∧
      status (some (metrics row before before after)) = .adverse ∧
      outcome [.within, .unresolved] = .openEvidence ∧
      outcome [.within, .unresolved, .adverse] = .adverse := by
  decide +kernel

private def publication := original "sha256:f15092c10d4d685672106f791e8e99407316b7d4f4a6df8026633cb8205b7e28"
  (include_str "../../fixtures/river_r03_migration_originals/publication.json")

-- Controlled mirror of the approved host inputs. No signer or real archive is involved in this fixture.
private def approved : Approval := {
  originals := documents.pins
  review := publication.measuredDigest
  selection := "sha256:5185378a8acefd95d06a841c1c82014b0a18c7db3a5e8e04f78ab1cfdda2c005"
  protocol := "sha256:e3a1886ba2b0641293146c3dafe33cefb75c532cdccbda994a76c8fa9f8302b3"
  trustSnapshot := "sha256:536a631e14253e2ed44e6b015b28a3f4d09f56bdffb28edced0556f351bba611"
  candidate := ⟨"sha256:c124697417a7182e9f6f14029e611cacda853da9a29277219e40d6ac121af2e0",
    "sha256:99d279cb6a1dd9052e7a5865e8d4afa3236372dd82b4024ff4094845bc1d327a",
    "sha256:44aea68ec48cb2e0ff828667bb6ae594244b8ce2e8ef876e349b8117f42b6264"⟩
  archive := archive
  centerlines := "sha256:357cebe3f7299ac9a44b8774aafea014424f07e1c53bce839eff1aa1d5878749"
  layer := "fixture_centerlines"
  provider := "fixture-centerline-provider"
  prospective := true
}

theorem riverR03_matches_approved_archive_publication :
    (check approved documents publication {}).isSome = true := by
  decide +kernel

theorem riverR03_rejects_foreign_candidate_and_custody :
    (check { approved with candidate := { approved.candidate with source := omitted.measuredDigest } }
      documents publication {}).isSome = false ∧
    (check { approved with prospective := false } documents publication {}).isSome = false ∧
    (check { approved with unavailable := [archive] } documents publication {}).isSome = false := by
  decide +kernel

#print axioms checkedLength_contains
#print axioms floorRoot_exact
#print axioms station_from_placement
#print axioms station_from_placement_contains
#print axioms metrics_enclose
#print axioms metrics_within_sound
#print axioms metrics_adverse_sound
#print axioms outcome_within_exact
#print axioms receipt_exact
#print axioms Checked.reviewByteMeaning
#print axioms riverR03_replays_complete_comparison_receipt
#print axioms riverR03_rejects_changed_exact_bound
#print axioms riverR03_rejects_omission_of_unresolved_gate
#print axioms riverR03_rejects_unselected_receipt
#print axioms riverR03_checks_exact_and_enclosing_metric_lengths
#print axioms riverR03_distinguishes_overlap_unsupported_and_adverse
#print axioms riverR03_matches_approved_archive_publication
#print axioms riverR03_rejects_foreign_candidate_and_custody

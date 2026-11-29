import GeoLean.RiverFormation.R03.MigrationOriginals

open GeoLean.RiverFormation.R03.MigrationGate
open GeoLean.RiverFormation.R03.MigrationPolyline
open GeoLean.RiverFormation.R03.MigrationOriginals

set_option maxRecDepth 16000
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

private def ambiguous : Documents := { documents with
  request := original "sha256:702596b679a8623ab97041d6e5d8a72bce53fdd9ddfea6f91f502a00d1ee662c"
    (include_str "../../fixtures/river_r03_migration_originals/ambiguous-request.json")
  followup := original "sha256:d8a0153a00dc21ce8fd681ff263278f8227c9a4e54eb09cbf2aa15e45275c65a"
    (include_str "../../fixtures/river_r03_migration_originals/ambiguous-followup.json")
}

private def leaky : Documents := { documents with
  request := original "sha256:3b73d1e33691f48aaafa9b809cfea56308d3528f2dccc1604b7a642a70eb1e5a"
    (include_str "../../fixtures/river_r03_migration_originals/leaky-request.json")
  forecast := original "sha256:63ed8d9c6120b11d1a15950dfb13c2158ddb560217c62bd96a2c5bc64a7cfc27"
    (include_str "../../fixtures/river_r03_migration_originals/leaky-forecast.json")
}

private def archive := "sha256:e8e82aa6e591b4ea4ca31c5f37f97dd704444b2aef1b4ca98cd4874831c87811"

private def support (doc : Documents) (selected : List String) (origin : String) : Option (List GateSupport) :=
  (reopen doc selected origin {}).map Prepared.support

theorem riverR03_migrationReplaysEveryOriginalGate : support documents documents.pins archive = some
    [⟨"bend", some (1/5), some (3/5), some (7/10)⟩, ⟨"upstream", none, none, none⟩] := by
  decide +kernel

theorem riverR03_migrationDoesNotSelectOneOfTwoOriginalStations :
    support ambiguous ambiguous.pins archive = some
      [⟨"bend", some (1/5), some (3/5), none⟩, ⟨"upstream", none, none, none⟩] := by
  decide +kernel

theorem riverR03_migrationRejectsReservedForecastMaterialAndForeignOriginals :
    support leaky leaky.pins archive = none ∧
      support ambiguous documents.pins archive = none ∧
      support documents documents.pins documents.baseline.measuredDigest = none := by
  decide +kernel

private def bend : Gate := ⟨(0, 0), (10, 0)⟩
private def observed : List Point := [(7, -1), (7, 1)]

theorem riverR03_migrationBlocksCollinearityTangencyAndOpenLineEnds :
    stationFraction bend [observed, [(3, 0), (4, 0)]] = none ∧
      stationFraction bend [observed, [(4, 1), (5, 0), (6, 1)]] = none ∧
      stationFraction bend [observed, [(5, 0), (5, -1)]] = none ∧
      stationFraction bend [[(0, -1), (0, 1)]] = none := by
  decide +kernel

theorem riverR03_migrationIgnoresContactsOutsideTheFiniteGate :
    stationFraction bend [observed, [(11, 0), (13, 0)], [(11, -1), (11, 1)]] = some (7/10) := by
  decide +kernel

#print axioms segment_crossing_sound
#print axioms segment_crossing_complete
#print axioms collinear_segment_blocks
#print axioms nontransverse_vertex_blocks
#print axioms segment_in_roster
#print axioms vertex_in_roster
#print axioms station_exact
#print axioms selected_segment_coordinate
#print axioms original_geometry
#print axioms riverR03_migrationReplaysEveryOriginalGate
#print axioms riverR03_migrationDoesNotSelectOneOfTwoOriginalStations
#print axioms riverR03_migrationRejectsReservedForecastMaterialAndForeignOriginals
#print axioms riverR03_migrationBlocksCollinearityTangencyAndOpenLineEnds
#print axioms riverR03_migrationIgnoresContactsOutsideTheFiniteGate

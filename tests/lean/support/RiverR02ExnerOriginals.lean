import GeoLean.RiverFormation.R02.ExnerOriginals

open GeoLean.RiverFormation.R02.ExnerOriginals

set_option maxRecDepth 12000
set_option maxHeartbeats 0

private def original (digest text : String) : Original := ⟨digest, text.toUTF8.data.toList⟩

private def selection : Documents := {
  request := original "sha256:277de0443a787f1d1542be8f9c0c60d488f26be89cdcaa3f52cafd5c6dfbd808"
    (include_str "../../fixtures/river_formation_r02_exner/request.json")
  chart := original "sha256:e9c2b14b2ef58da53d88d87082ded76585aff9e29eb1fd8edcc55c669a8a619c"
    (include_str "../../fixtures/river_formation_r02_exner/chart.json")
  opening := original "sha256:2d5d5591606919ae4dd4064dfba4b463627192f9b1615e050c48de1bba0c0949"
    (include_str "../../fixtures/river_formation_r02_exner/opening.json")
  closing := original "sha256:038d00dab6b87da6dce209e9ec6bb079964a06ca13c0a487ef1471e0f6667e77"
    (include_str "../../fixtures/river_formation_r02_exner/closing.json")
  flux := original "sha256:748e0addb0cae88e2824850c3d4ffff6db469460070c6544005a212107b35039"
    (include_str "../../fixtures/river_formation_r02_exner/flux.json")
  report := original "sha256:eb740c87fef958229dfdcda993fa1ae02d87c30f8d1d6dffd6ec0fa069cadf8c"
    (include_str "../../fixtures/river_formation_r02_exner/report.json")
}

private def optimistic : Documents := { selection with
  report := original "sha256:da626e8ded0f4620b81468fbd60410df614aaea414057f8a0fbf07451ca03803"
    (include_str "../../fixtures/river_formation_r02_exner/optimistic-report.json") }

private def promoted : Documents := { selection with
  report := original "sha256:dbbf2c3e5f012c5a76eaec05d1f241f519672da6f6689a222ff1d515defd00bf"
    (include_str "../../fixtures/river_formation_r02_exner/promoted-report.json") }

private def moved : Documents := { selection with
  request := original "sha256:45c5897c156b8cdd3c3f8394d15b83dec50a11aa99a807377ad7071598400889"
    (include_str "../../fixtures/river_formation_r02_exner/moved-face-request.json")
  flux := original "sha256:ffd6ffff85829a1f0b317bb350834bd5ee464a454bdc34ff036421c279503ba4"
    (include_str "../../fixtures/river_formation_r02_exner/moved-face-flux.json") }

private def shifted : Documents := { selection with
  request := original "sha256:6f65819d3206437caf941aaadc51ef5f8f6b7158d1515d4597e6ffcf73ddca77"
    (include_str "../../fixtures/river_formation_r02_exner/shifted-clock-request.json")
  flux := original "sha256:d63cd66db0308681c34ccdc30b67115516f705127b35e0b6fbcc9a483973f157"
    (include_str "../../fixtures/river_formation_r02_exner/shifted-clock-flux.json") }

private inductive Observation where
  | accepted
  | rejected (failure : Failure)
  deriving DecidableEq

private def observe (pins : List String) (documents : Documents) : Observation :=
  match check pins documents {} with
  | .ok _ => .accepted
  | .error reason => .rejected reason

theorem riverR02_originalReport : observe selection.pins selection = .accepted := by
  decide +kernel

theorem riverR02_rejectsForeignReport : observe selection.pins optimistic = .rejected .originalMismatch := by
  decide +kernel

theorem riverR02_rejectsNarrowedLocalBand : observe optimistic.pins optimistic = .rejected .calculationMismatch := by
  decide +kernel

theorem riverR02_rejectsPromotion : observe promoted.pins promoted = .rejected .reportRejected := by
  decide +kernel

theorem riverR02_rejectsRepinnedFace : observe moved.pins moved = .rejected .inputsRejected := by
  decide +kernel

theorem riverR02_rejectsRepinnedClock : observe shifted.pins shifted = .rejected .inputsRejected := by
  decide +kernel

#print axioms Checked.inputByteMeaning
#print axioms Checked.reportByteMeaning
#print axioms Checked.grainExact
#print axioms Checked.reportedOpeningSound
#print axioms Checked.reportedGrainSound
#print axioms riverR02_originalReport
#print axioms riverR02_rejectsForeignReport
#print axioms riverR02_rejectsNarrowedLocalBand
#print axioms riverR02_rejectsPromotion
#print axioms riverR02_rejectsRepinnedFace
#print axioms riverR02_rejectsRepinnedClock

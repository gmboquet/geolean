import GeoLean.RiverFormation.R01.ClippedProfileArea

namespace GeoLean.RiverFormation.R01.ClippedProfileAreaFixture

open GeoLean.Wire GeoLean.RiverFormation.R01.ClippedProfileArea

def documents : Documents :=
  { request := ⟨"sha256:c46c88eb93c080a3ecf1afd58f663e8b7254e2a69580276ec09af88b6a01ada8", (include_str "request.json").toUTF8.data.toList⟩
    table := ⟨"sha256:b86616e7f21ff4d42d0e6f9e171c51c26e3bdb0d76027f95c5f62e180a7b9881", (include_str "survey-stations.txt").toUTF8.data.toList⟩
    report := ⟨"sha256:d7e2192e1782dd89a3310db29e6b95f139bd9b7093f80bb940ab4d66b57d6675", (include_str "result.json").toUTF8.data.toList⟩ }

def selection (material : Documents) : Selected :=
  { pins := material.pins
    surveyDigest := "sha256:f4e595dba88f5d151e39ad304e3df009e80a0bcb4e10842f9abc5036f88b551f"
    noChangePredictorDigest := "sha256:29d1edf49fa9a5ee25782e606020ff6aeebda8d6279eca42bac57264ca767d7d"
    sectionId := "synthetic-section"
    datum := "synthetic-vertical-datum"
    baselineDate := "2000-01-01"
    targetDate := "2001-01-01"
    reportLocator := "Synthetic fixed-width table"
    forecastInputRole := "Baseline surveyed station offsets and elevations" }

def limits : Limits := {bytes := 3000, depth := 6, nodes := 192, stringChars := 256}

inductive Outcome where
  | accepted (scope : Rat × Rat) (score : Score)
  | rejected (failure : Failure)
  deriving DecidableEq, Repr

def observe (material : Documents) : Outcome :=
  match check (selection material) material limits with
  | .ok checked => .accepted (checked.parsed.left, checked.parsed.right) checked.parsed.reported
  | .error why => .rejected why

#guard observe documents = .accepted (41 / 4, 41 / 2) ⟨41 / 2, 0, 2, 41 / 2, false⟩
#eval observe documents

end GeoLean.RiverFormation.R01.ClippedProfileAreaFixture

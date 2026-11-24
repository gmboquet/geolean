import GeoLean.Coupling.ExtractionDewatering

namespace GeoLean.ExtractionDewateringFixture

open GeoLean.Coupling.ExtractionDewatering

-- Version geolean-extraction-dewatering-fixture/1, projected from finite-window-v1.json.
def original : Pair where
  support := {
    protocol := ⟨"sha256:f46d5431fd94410090ccddc2bebf1e69a442628e5cf4379e28c04300ed1cd44b", 96⟩
    baselineRun := ⟨"sha256:17c557fb1d0210850968d80fee83568c92af1ee5be8cd7ad8192164c1076f388", 226⟩
    changedRun := ⟨"sha256:4b1482e5b26c9cb9f3dd83a56f995c798e5d24a8116280195c4b21411ca8874e", 226⟩
    request := ⟨"sha256:dd5c76657c78f46bbe0c8078f9985e951b5826b8b1bc9c3e681f586bb09503b1", 276⟩
    route := ⟨"sha256:b06981594d3088a0ced75e08f99b16d2d458df540ea9f883eb0ec9af2a83a80f", 282⟩
    baselineIntake := ⟨"sha256:71df2816b6e6f7b2c5930dadc29634297c1160e3f6e5abc19f8a170f9bd7b550", 241⟩
    baselineReceiver := ⟨"sha256:f69cfdc598872252b9d9c615f4b9f7e944459b65cf87ee6bd86a28ccf2e9ed02", 225⟩
    changedIntake := ⟨"sha256:1a57840e12b9ccccaf01e40c06b2ed2595e5a05b311001a91f786bdaf8c0b143", 240⟩
    changedReceiver := ⟨"sha256:89d8fc6993665401607299f5791149eaaadbb4ca4b056763578b718c48799aa9", 224⟩
    sourceBoundary := "synthetic-site-discharge"
    receiverBoundary := "synthetic-receiver-inlet"
    direction := .sourceToReceiver
    startSeconds := 10
    endSeconds := 12
  }
  baseline := {
    injection := 1
    dewatering := 3
    siteOtherIn := 4
    siteOtherOut := 1
    siteStorageChange := 1
    receivedDewatering := 3
    receiverOtherIn := 1
    receiverOut := 2
    receiverStorageChange := 2
  }
  changed := {
    injection := 1
    dewatering := 5
    siteOtherIn := 4
    siteOtherOut := 1
    siteStorageChange := -1
    receivedDewatering := 5
    receiverOtherIn := 1
    receiverOut := 4
    receiverStorageChange := 2
  }

theorem exact_original_pair_admitted : (check original original).isSome = true := by
  decide +kernel

theorem matched_local_and_combined_budgets :
    original.baseline.handoffResidual = 0 ∧ original.baseline.siteResidual = 0 ∧
    original.baseline.receiverResidual = 0 ∧ original.baseline.externalResidual = 0 ∧
    original.changed.handoffResidual = 0 ∧ original.changed.siteResidual = 0 ∧
    original.changed.receiverResidual = 0 ∧ original.changed.externalResidual = 0 := by
  decide +kernel

theorem paired_drainage_effect :
    original.changed.dewatering - original.baseline.dewatering = 2 ∧
    original.changed.receiverOut - original.baseline.receiverOut = 2 ∧
    original.changed.siteStorageChange = -1 := by
  decide +kernel

#print axioms exact_original_pair_admitted
#print axioms matched_local_and_combined_budgets
#print axioms paired_drainage_effect

end GeoLean.ExtractionDewateringFixture

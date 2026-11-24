import GeoLean.Flooding.R02.CoastalOutfall

namespace GeoLean.CoastalOutfallFixture

open GeoLean.Flooding.R02.CoastalOutfall

-- Version geolean-flooding-r02-coastal-outfall-fixture/1, projected from period-v1.json.
def original : Selection where
  support := {
    clock := ⟨"sha256:900da9d16086bbef0c84bb16cacd6ec275564f221cde69ebcc5ff5048003357c", 53⟩
    verticalDatum := ⟨"sha256:c3e87bffd4752f518b88cef7c12147697024acb063c4e0843c5ad4c8ac9ce606", 51⟩
    mesh := ⟨"sha256:76ef1627b3d1a490fa93bff50665fa0ea725b8a158a185e6d1259a05f5ac5b4b", 50⟩
    inland := ⟨"sha256:a664d12ed2a6ecce6c6875213d7247aefa84595e02ffe7d8c7df286d591b95f8", 126⟩
    coast := ⟨"sha256:7fc9c901fe72d612327bba32c8d21ac72ded2b06ae5655beb0cd2577ce8aae41", 126⟩
    targetMap := ⟨"sha256:f33267d1624927302f406485b32444c1e255dd8b5bcb84d2372a3b5c6a165a75", 223⟩
    boundaryModel := ⟨"sha256:697154db7b31bf6296a2c3c92c2630913f5fafac4df685aa2975ba24e9b6de61", 86⟩
    boundaryForcing := ⟨"sha256:df7e96d807caa7e3c0138a3a9b38d62c77e510d4cacaa9457f3e5ae3ef3ddf82", 126⟩
    boundaryPlan := ⟨"sha256:c7ab41f6127e4ac90df7edf8d6304eee1a8e613b5ba4117f07bbb734bfdf52e7", 186⟩
    boundaryWitness := ⟨"sha256:cf34307f6dcf838e3c3da76decc1128d292bcb3fced05ce51c5e1ac4e09b0ce1", 178⟩
    waterBudgetWitness := ⟨"sha256:fbec776ecc1ab93e060f57584c3d0a7baf7c26a435ed0eee18b75955adc2d37a", 237⟩
    registration := ⟨"sha256:a03e3c6fb537548261acef02e2592b826e9c8c3d55bdd3b582d401b920b480a9", 314⟩
    outfall := "synthetic-outfall"
    start := 20
    finish := 22
    gate := .outflowOnly
  }
  coastalStage := ⟨2, 3⟩
  inlandStage := ⟨4, 5⟩
  conductance := ⟨1, 2⟩
  ledger := {
    netIntoInland := ⟨-12, -2⟩
    netIntoCoast := ⟨2, 12⟩
    grossIntoInland := ⟨0, 0⟩
    grossIntoCoast := ⟨2, 12⟩
  }
  inlandBalance := {
    opening := 10
    closing := 9
    otherNetInward := 1
  }
  coastalBalance := {
    opening := 20
    closing := 21
    otherNetInward := -1
  }

theorem original_outfall_admitted : (check original original).isSome = true := by
  decide +kernel

theorem exact_directional_bands :
    original.reconstruct.netIntoInland = ⟨-12, -2⟩ ∧ original.reconstruct.netIntoCoast = ⟨2, 12⟩ ∧
    original.reconstruct.grossIntoInland = ⟨0, 0⟩ ∧ original.reconstruct.grossIntoCoast = ⟨2, 12⟩ := by
  decide +kernel

theorem exact_realized_period_balances :
    original.netIntoInland 3 4 1 = -2 ∧
    original.inlandBalance.residual (original.netIntoInland 3 4 1) = 0 ∧
    original.coastalBalance.residual (-(original.netIntoInland 3 4 1)) = 0 := by
  decide +kernel

theorem gate_modes_have_distinct_forward_and_reverse_behaviour :
    Gate.outflowOnly.flow 3 = 0 ∧ Gate.outflowOnly.flow (-3) = -3 ∧
    Gate.bidirectional.flow 3 = 3 ∧ Gate.closed.flow (-3) = 0 := by
  decide +kernel

#print axioms original_outfall_admitted
#print axioms exact_directional_bands
#print axioms exact_realized_period_balances
#print axioms gate_modes_have_distinct_forward_and_reverse_behaviour

end GeoLean.CoastalOutfallFixture

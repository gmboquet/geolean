import GeoLean.RiverFormation.R02.NetworkSediment

namespace GeoLean.NetworkSedimentFixture

open GeoLean.RiverFormation.R02.NetworkSediment

-- Exact synthetic projections from separately selected network documents.
def original : Selection where
  origins := {
    chart := ⟨"sha256:2fccc499797e80bdcb17ffb019d3493b799acf396f822c2233103ee714e77fe5", 108⟩
    roster := ⟨"sha256:6b35706ed8b8e95550065fbcb1a668c6a1dec9fc7d038ff8b7f3732ae917e901", 243⟩
    stockAndBoundary := ⟨"sha256:77b1c5ddda162a67352ee6570293e1fa1cc86bd54073c61492ba1cc51c2c2f70", 436⟩
    faces := ⟨"sha256:784151eead7ae5fe955378568f8b017201b2eeed4e1a3ac1e566ec2bc322afd0", 267⟩
    report := ⟨"sha256:607c4c7a30a41b2b897cd77304ab68c1d5e0558fcef915951418a44e7650d3f5", 683⟩
    grain := "synthetic-grain"
    start := 0
    finish := 1
  }
  reaches := [
    { id := "upper-bedrock", kind := .bedrock, opening := 5, closing := 7, boundaryIn := 3, boundaryOut := 0, localSupply := 4 },
    { id := "alluvial-tributary", kind := .alluvial, opening := 3, closing := 3, boundaryIn := 2, boundaryOut := 0, localSupply := 0 },
    { id := "alluvial-main", kind := .alluvial, opening := 2, closing := 5, boundaryIn := 0, boundaryOut := 4, localSupply := 0 }
  ]
  edges := [
    { id := "shared-upper", donor := "upper-bedrock", receiver := "alluvial-main", mass := 6 },
    { id := "shared-tributary", donor := "alluvial-tributary", receiver := "alluvial-main", mass := 2 }
  ]
  tolerance := 1 / 2
  report := {
    reaches := [
      { id := "upper-bedrock", netInternal := -6, residual := -1, withinTolerance := false },
      { id := "alluvial-tributary", netInternal := -2, residual := 0, withinTolerance := true },
      { id := "alluvial-main", netInternal := 8, residual := 1, withinTolerance := false }
    ]
    networkResidual := 0
    networkWithinTolerance := true
    allReachesWithinTolerance := false
  }

theorem exact_network_admitted : (check original original).isSome = true := by
  decide +kernel

theorem exact_local_transfers_and_adverse_decisions :
    original.report.reaches.map ReachReport.netInternal = [-6, -2, 8] ∧
      original.report.reaches.map ReachReport.residual = [-1, 0, 1] ∧
      original.report.reaches.map ReachReport.withinTolerance = [false, true, false] := by
  decide +kernel

theorem exact_open_boundary_and_stock_totals :
    (original.reaches.map Reach.boundaryIn).sum = 5 ∧
      (original.reaches.map Reach.localSupply).sum = 4 ∧
      (original.reaches.map Reach.boundaryOut).sum = 4 ∧
      (original.reaches.map Reach.closing).sum - (original.reaches.map Reach.opening).sum = 5 ∧
      original.report.networkResidual = 0 := by
  decide +kernel

#print axioms exact_network_admitted
#print axioms exact_local_transfers_and_adverse_decisions
#print axioms exact_open_boundary_and_stock_totals

end GeoLean.NetworkSedimentFixture

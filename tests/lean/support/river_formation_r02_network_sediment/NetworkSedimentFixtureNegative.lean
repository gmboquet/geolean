import NetworkSedimentFixture

namespace GeoLean.NetworkSedimentFixture

open GeoLean.RiverFormation.R02.NetworkSediment

def changedEdges : List Transfer :=
  original.edges.modify 0 fun edge => { edge with receiver := "outside-network" }

-- The changed face is rebound and its report is recomputed on identical stocks and outside fluxes.
def altered : Selection :=
  { original with
    origins := { original.origins with
      faces := ⟨"sha256:ae7d3e534dd02ef452f866703dd8f73e2210e6637133e7475a40daad8dfd66d0", 269⟩
      report := ⟨"sha256:30e5ac7437557b2ab64d2f546875cab7d9d6bd23bd11e746ae6387f1d754dd81", 686⟩
    }
    edges := changedEdges
    report := summarize original.reaches changedEdges original.tolerance
  }

theorem outside_receiver_refused : (check original altered).isNone = true := by
  decide +kernel

theorem recomputed_report_keeps_original_roster_and_mass :
    altered.reaches = original.reaches ∧
      altered.edges.map Transfer.mass = original.edges.map Transfer.mass ∧
      altered.edges.map Transfer.donor = original.edges.map Transfer.donor ∧
      altered.report = summarize altered.reaches altered.edges altered.tolerance ∧
      altered.report.networkResidual = -6 := by
  decide +kernel

theorem outside_receiver_refused_under_reselection :
    ((altered.edges[0]?).map Transfer.receiver) = some "outside-network" ∧
      "outside-network" ∉ altered.reaches.map Reach.id ∧
      (check altered altered).isNone = true := by
  decide +kernel

#print axioms outside_receiver_refused
#print axioms recomputed_report_keeps_original_roster_and_mass
#print axioms outside_receiver_refused_under_reselection

end GeoLean.NetworkSedimentFixture

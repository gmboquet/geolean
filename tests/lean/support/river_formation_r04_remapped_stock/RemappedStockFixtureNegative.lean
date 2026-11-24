import RemappedStockFixture

namespace GeoLean.RemappedStockFixture

open GeoLean.RiverFormation.R04.RemappedStock

def alteredDonors : List Donor :=
  original.donors.modify 0 fun donor =>
    { donor with allocations := donor.allocations.modify 0 fun share => { share with receiver := "new-east" } }

-- The changed allocation and recomputed report use the exact original eligible routes and measurements.
def altered : Selection :=
  { original with
    origins := { original.origins with
      allocationMasses := ⟨"sha256:f467a0e7bd460cc53ef75cee70e9ffbf28b06da3f5f429faf8033dcecd3891b0", 318⟩
      report := ⟨"sha256:d403d4016abe456d10a5ddd3efc4897138db51027d68612c339855a147d24758", 941⟩
    }
    donors := alteredDonors
    report := summarize alteredDonors original.receivers original.tolerance
  }

theorem unsupported_overlap_refused : (check original altered).isNone = true := by
  decide +kernel

theorem unchanged_boundaries_and_combined_balance :
    altered.donors.map Donor.eligible = original.donors.map Donor.eligible ∧
      altered.donors.map Donor.opening = original.donors.map Donor.opening ∧
      altered.donors.map Donor.removed = original.donors.map Donor.removed ∧
      altered.receivers = original.receivers ∧
      altered.report = summarize altered.donors altered.receivers altered.tolerance ∧
      altered.report.combinedResidual = 0 ∧ altered.report.receivers.map ReceiverReport.residual = [7, -7] := by
  decide +kernel

theorem registered_receiver_without_eligibility_refused_on_reselection :
    "new-east" ∈ altered.receivers.map Receiver.id ∧
      ((altered.donors[0]?).map Donor.eligible) = some ["new-west"] ∧
      (check altered altered).isNone = true := by
  decide +kernel

#print axioms unsupported_overlap_refused
#print axioms unchanged_boundaries_and_combined_balance
#print axioms registered_receiver_without_eligibility_refused_on_reselection

end GeoLean.RemappedStockFixture

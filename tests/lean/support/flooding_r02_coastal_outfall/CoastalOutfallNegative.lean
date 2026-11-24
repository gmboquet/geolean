import CoastalOutfall

namespace GeoLean.CoastalOutfallFixture

open GeoLean.Flooding.R02.CoastalOutfall

-- The original measured stages, time support and postings stay fixed.
def altered : Selection := {original with support := {original.support with gate := .closed}}

theorem substituted_gate_refused : (check original altered).isNone = true := by
  decide +kernel

theorem closed_gate_reconstruction_is_zero :
    altered.reconstruct.netIntoInland = ⟨0, 0⟩ ∧ altered.reconstruct.netIntoCoast = ⟨0, 0⟩ ∧
    altered.reconstruct.grossIntoInland = ⟨0, 0⟩ ∧ altered.reconstruct.grossIntoCoast = ⟨0, 0⟩ := by
  decide +kernel

theorem old_posting_refused_under_reselection :
    altered.ledger = original.ledger ∧ altered.coastalStage = original.coastalStage ∧
    altered.inlandStage = original.inlandStage ∧ altered.conductance = original.conductance ∧
    altered.inlandBalance = original.inlandBalance ∧ altered.coastalBalance = original.coastalBalance ∧
    (check altered altered).isNone = true := by
  decide +kernel

#print axioms substituted_gate_refused
#print axioms closed_gate_reconstruction_is_zero
#print axioms old_posting_refused_under_reselection

end GeoLean.CoastalOutfallFixture

import GeoLean.Coupling.PostfireRunoffRecovery

namespace GeoLean.PostfireRunoffRecoveryFixture

open GeoLean.Coupling.PostfireRunoffRecovery

-- Version geolean-postfire-runoff-fixture/1, projected from recovery-v1.json.
def original : Selection where
  support := {
    protocol := ⟨"sha256:0364cd79748e60fbdce1663d3eaf341a08aa9c63350eb351964d94031864efba", 196⟩
    producer := ⟨"sha256:8eaad5e28e5a8669a07ef4f18c94108dec8ee618288ac50ff0c7a0cb5a3297d2", 400⟩
    receiverInput := ⟨"sha256:f4c7fd60d2c2f806233a9223a872d407708a1cceaace492aaab3ed4783113ece", 414⟩
    receiverRegistration := ⟨"sha256:28e8c11eecc2f563c74dfac6af427de274d37e043e66f6f6f91c9d7f88237f94", 187⟩
    request := ⟨"sha256:9ffac87f3efac57e9552bd99e0f205cbf313d5ee81fe011aab88ab159f1ea0dd", 260⟩
    signedIssue := ⟨"sha256:add5a3f141a5245048ad390cef8f37aba2308fff1b76edbb43f494afb5afb856", 122⟩
    event := "synthetic-postfire"
    catchment := "synthetic-basin"
    frame := "synthetic-grid"
    epoch := "UNIX_UTC"
    role := .baseline
    issueTime := 5
    burnStart := 8
    burnFinish := 10
  }
  rows := [{ start := 10, finish := 20, input := 10, exported := 6, retained := 2, storageChange := 1 },
    { start := 20, finish := 40, input := 3, exported := 5, retained := 1, storageChange := -2 }]
  imports := [{ start := 10, finish := 20, amount := 6 },
    { start := 20, finish := 40, amount := 5 }]
  tolerance := 1

theorem selected_runoff_imports_admitted : (check original original).isSome = true := by
  decide +kernel

theorem local_and_horizon_balances :
    (original.rows.map Row.residual) = [1, -1] ∧
    (original.imports.map RunoffImport.amount).sum = 11 ∧
    (original.rows.map Row.storageChange).sum = -1 ∧
    original.horizonResidual = 0 ∧ original.budgetPass = true := by
  decide +kernel

def secondWindow : Row := original.rows[1]'(by decide +kernel)

theorem signed_second_window_residual_enclosed :
    (⟨-5, 1⟩ : Band).Contains secondWindow.residual := by
  have band := secondWindow.residual_enclosed ⟨2, 4⟩ ⟨5, 6⟩ ⟨1, 2⟩ ⟨-3, -1⟩
    (by unfold Band.Contains; decide +kernel) (by unfold Band.Contains; decide +kernel)
    (by unfold Band.Contains; decide +kernel) (by unfold Band.Contains; decide +kernel)
  norm_num [Band.Contains] at band ⊢
  exact band

#print axioms selected_runoff_imports_admitted
#print axioms local_and_horizon_balances
#print axioms signed_second_window_residual_enclosed

end GeoLean.PostfireRunoffRecoveryFixture

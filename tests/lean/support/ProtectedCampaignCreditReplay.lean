import GeoLean.RecordedRun

namespace GeoLean.ProtectedCampaignCreditFixture

open GeoLean.RecordedRun GeoLean.RecordedRun.FixedCampaign

set_option maxRecDepth 10000

private def original : List UInt8 :=
  (include_str "../../fixtures/fixed_campaign_lineage/completed_failed_aborted.json").toUTF8.data.toList

private def limits : Wire.Limits := { bytes := 8192, depth := 8, nodes := 256 }

private def fixtureMatches : Bool :=
  match replayProtected original limits with
  | .error _ => false
  | .ok campaign =>
    let rows := campaign.rows
    let repeated := rows ++ rows
    decide (rows.map (fun row => row.outcome.status) = [.completed, .failed, .aborted] ∧
      recordedSamples rows = {"source0", "source1", "source2"} ∧
      recordedSamples repeated = recordedSamples rows ∧
      completedRewards campaign.header rows [] = {"reward0"} ∧
      completedRewards campaign.header repeated [] = {"reward0"} ∧
      completedRewards campaign.header repeated ["source0"] = ∅)

#guard fixtureMatches

theorem protected_fixture_keeps_credit_boundary {campaign : Campaign}
    (accepted : replayProtected original limits = .ok campaign) :
    recordedSamples (campaign.rows ++ campaign.rows) = recordedSamples campaign.rows ∧
    completedRewards campaign.header (campaign.rows ++ campaign.rows) ["source0"] =
      completedRewards campaign.header campaign.rows ["source0"] ∧
    ∀ row ∈ campaign.rows, "source0" ∈ row.creditInputs campaign.header →
      row.outcome.reward ∉ completedRewards campaign.header (campaign.rows ++ campaign.rows) ["source0"] := by
  obtain ⟨_, _, samples, rewards, _, withdrew⟩ :=
    protected_campaign_replay_retains_declared_credit accepted ["source0"]
  exact ⟨samples, rewards, fun row present source => withdrew row present "source0" source (by simp)⟩

/-- Replay the prepared protected historical projection and keep the withdrawal
on the same recorded observation. -/
def run (file : System.FilePath) (withdrawn : String) : IO Unit := do
  let raw ← IO.FS.readBinFile file
  let .ok campaign := replayProtected raw.data.toList { bytes := 2 * 1024 * 1024, nodes := 100000, depth := 8 }
    | throw (IO.userError "Selected protected campaign rejected")
  let rows := campaign.rows
  let repeated := rows ++ rows
  let sampleCount := (recordedSamples rows).card
  let retained := completedRewards campaign.header rows []
  let remaining := completedRewards campaign.header rows [withdrawn]
  unless decide (recordedSamples repeated = recordedSamples rows ∧
      completedRewards campaign.header repeated [] = retained ∧
      completedRewards campaign.header repeated [withdrawn] = remaining) do
    throw (IO.userError "Repeating the declared rows changed samples or retained credit")
  let counts := [sampleCount, campaign.count .fit, campaign.count .calibration,
    campaign.count .confirmation, retained.card, remaining.card]
  IO.println (String.intercalate "," (counts.map toString))

#print axioms protected_fixture_keeps_credit_boundary

end GeoLean.ProtectedCampaignCreditFixture

def main (args : List String) : IO Unit := do
  let [file, withdrawn] := args
    | throw (IO.userError "Expected the prepared protected projection and selected withdrawal key")
  GeoLean.ProtectedCampaignCreditFixture.run ⟨file⟩ withdrawn

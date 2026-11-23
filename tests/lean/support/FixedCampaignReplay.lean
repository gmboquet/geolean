import GeoLean.RecordedRun.FixedCampaign
import Mathlib.Data.Finset.Card

open GeoLean.RecordedRun.FixedCampaign

def main (args : List String) : IO Unit := do
  let limits : GeoLean.Wire.Limits := {bytes := 2 * 1024 * 1024, nodes := 100000, depth := 8}
  let (campaign, witness) ← match args with
    | [path] => do
      let bytes ← IO.FS.readBinFile path
      match replayProtected bytes.data.toList limits with
      | .ok campaign => pure (campaign, [])
      | .error .projection => throw (IO.userError "Fixed-count ledger projection rejected")
      | .error .feedbackBoundary => throw (IO.userError "Protected feedback boundary rejected")
    | ["--witnessed", path] => do
      let bytes ← IO.FS.readBinFile path
      let some record := replayWitnessed bytes.data.toList limits
        | throw (IO.userError "Witnessed fixed-count projection rejected")
      pure (record.campaign, [record.witnessSequence])
    | _ => throw (IO.userError "Expected one fixed-count ledger projection")
  let counts := [campaign.rows.length, campaign.count .fit, campaign.count .calibration,
    campaign.count .confirmation, (completedRewards campaign.header campaign.rows []).card,
    campaign.auditSlots.length + witness.length] ++ witness
  IO.println (String.intercalate "," (counts.map toString))

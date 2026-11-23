import GeoLean.RecordedRun.FixedCampaign
import Mathlib.Data.Finset.Card

open GeoLean.RecordedRun.FixedCampaign

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "Expected one fixed-count ledger projection")
  let bytes ← IO.FS.readBinFile path
  let campaign ← match replayProtected bytes.data.toList {bytes := 2 * 1024 * 1024, nodes := 100000, depth := 8} with
    | .ok campaign => pure campaign
    | .error .projection => throw (IO.userError "Fixed-count ledger projection rejected")
    | .error .feedbackBoundary => throw (IO.userError "Protected feedback boundary rejected")
  let counts := [campaign.rows.length, campaign.count .fit, campaign.count .calibration,
    campaign.count .confirmation, (completedRewards campaign.header campaign.rows []).card,
    campaign.auditSlots.length]
  IO.println (String.intercalate "," (counts.map toString))

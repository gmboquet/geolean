import GeoLean.Statistics.InputBridge
import GeoLean.Statistics.MeanReportSource
namespace GeoLean.Statistics.InputBridgeSource
open GeoLean.Wire GeoLean.Wire.Fields
def claim? (bits : Nat) (value : Value) : Option InputBridge.Claim := do
  let f ← object? ["format","report","grid","radius"] value
  literal? "scicert-input-bridge-claim/0.1" (← field? f "format")
  some ⟨← MeanReportSource.claim? bits (← field? f "report"),
    ← natural? 2147483647 (← field? f "grid"),← rational? bits (← field? f "radius")⟩
end GeoLean.Statistics.InputBridgeSource

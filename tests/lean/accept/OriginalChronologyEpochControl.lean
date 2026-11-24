import GeoLean.Statistics.E2EChronologyObservations

namespace GeoLean.OriginalChronologyEpochControl
open GeoLean.Statistics.E2EChronologyObservations EpochFrame
open GeoLean.Wire GeoLean.Wire.Fields

set_option maxRecDepth 100000
set_option maxHeartbeats 360000000

private def protocol := include_str "../../fixtures/e2e_observations/protocol.json"
private def chronology := include_str "../../fixtures/e2e_observations/chronology.csv"
private def context := include_str "../../fixtures/e2e_observations/context.json"
private def limits : Limits := { bytes := 32768, depth := 32, nodes := 4096 }
private def epochDigitOffset : Nat := 12446

private def checkChangedEpoch : Option Bool := do
  let original := context.toUTF8.data.toList
  guard (original[epochDigitOffset]? = some 48)
  let changed := original.set epochDigitOffset 49
  let roster ← decodeBytes (fun value => reconstruct value chronology.toUTF8.data.toList)
    protocol.toUTF8.data.toList limits
  let .object fields ← decodeBytes some changed limits | none
  let .object epoch ← field? fields "epoch_map" | none
  literal? "1951/1" (← field? epoch "reference_epoch_ce")
  return (replayOriginalCoordinates roster changed limits).isNone

/-- Changing one epoch digit keeps the JSON valid and causes the chronology replay to refuse it. -/
theorem changed_epoch_refused : checkChangedEpoch = some true := by decide +kernel

#print axioms changed_epoch_refused

end GeoLean.OriginalChronologyEpochControl

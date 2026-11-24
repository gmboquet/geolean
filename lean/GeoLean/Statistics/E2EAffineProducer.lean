import GeoLean.Statistics.E2EAffineContext
import GeoLean.Dynamics.FEMForcingTransfer

/-! Source-bound correspondence between the normalized observation context
and the producer's replayed affine readout maps. -/
namespace GeoLean.Statistics.E2EAffineProducer

open GeoLean.Wire GeoLean.Wire.Fields
open GeoLean.Dynamics.ForcedMultirateHistory
open E2EAffineContext (Pins Observation)

def observationValues (row : Observation) : ℚ × ℚ × ℚ :=
  (row.time, row.first, row.second)

structure Replay where
  context : E2EAffineContext.Replay
  original : OriginalHistory
  enclosure : Result
  sameObservations : context.observations.map observationValues = original.observations
  enclosed : original.replayEnclosure = some enclosure

/-- Retain the scoped enclosure even when the original tolerance is not met.
Both source and report are already strict decoded documents. -/
def replay (limits : Limits) (bits resultBits : Nat) (pins : Pins)
    (protocolBytes contextBytes affineBytes readoutBytes : List UInt8) (producerHistory : Value) :
    Option Replay := do
  let context ← E2EAffineContext.replayBytes limits bits pins protocolBytes contextBytes affineBytes readoutBytes
  let affine ← decodeBytes some affineBytes limits
  GeoLean.Dynamics.FEMForcingTransfer.checkOriginalAffineSource affine producerHistory
  let .object fields := producerHistory | none
  let .object producer ← field? fields "producer_output" | none
  literal? pins.model (← field? producer "source_digest")
  let original ← decodeOriginalHistory bits resultBits producerHistory
  if same : context.observations.map observationValues = original.observations then
    let evaluated := original.replayEnclosure
    if checked : evaluated.isSome then
      let enclosure := evaluated.get checked
      return ⟨context, original, enclosure, same, Option.eq_some_of_isSome checked⟩
    else none
  else none

def FromOriginal (limits : Limits) (bits resultBits : Nat) (pins : Pins)
    (protocolBytes contextBytes affineBytes readoutBytes historyBytes : List UInt8) (result : Replay) :
    Prop :=
  ∃ document, Grammar.ByteDocument historyBytes document ∧
    replay limits bits resultBits pins protocolBytes contextBytes affineBytes readoutBytes document = some result

theorem replay_original {limits bits resultBits pins protocolBytes contextBytes affineBytes
    readoutBytes historyBytes document result}
    (original : Grammar.ByteDocument historyBytes document)
    (checked : replay limits bits resultBits pins protocolBytes contextBytes affineBytes readoutBytes document =
      some result) :
    FromOriginal limits bits resultBits pins protocolBytes contextBytes affineBytes readoutBytes historyBytes result :=
  ⟨document, original, checked⟩

theorem Replay.readouts_from_law (result : Replay) :
    result.context.observations.map observationValues =
      result.original.fields.map (fun (time, point) =>
        (time, result.original.history.maps.1.at point, result.original.history.maps.2.at point)) :=
  result.sameObservations.trans (OriginalHistory.replayEnclosure_centers result.enclosed)

theorem Replay.real_readouts_from_law (result : Replay) :
    result.context.observations.map (fun row => ((row.time : ℝ), (row.first : ℝ), (row.second : ℝ))) =
      result.original.fields.map (fun (time, point) =>
        ((time : ℝ), result.original.history.maps.1.atReal point.real,
          result.original.history.maps.2.atReal point.real)) := by
  have same := congrArg (List.map (fun row : ℚ × ℚ × ℚ =>
    ((row.1 : ℝ), (row.2.1 : ℝ), (row.2.2 : ℝ)))) result.readouts_from_law
  simpa only [List.map_map, Function.comp_def, observationValues, OutputMap.atReal_cast] using same

end GeoLean.Statistics.E2EAffineProducer

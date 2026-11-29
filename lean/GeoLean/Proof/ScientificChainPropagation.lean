import GeoLean.Dynamics.AffineForcingWindow
import GeoLean.Proof.ScientificChainMeasurements
import GeoLean.Proof.ScientificChainTargetTransport
import GeoLean.Statistics.AffineProjection
import Lean.Data.Json

/-! Original stage and historical input transport for the finite joint profile. -/
namespace GeoLean.Proof.ScientificChainPropagation

open GeoLean.Proof.ScientificChainSource
open GeoLean.Proof.ScientificChainMeasurements
open GeoLean.Wire.Fields Lean

open GeoLean.Dynamics GeoLean.UQ GeoLean.Statistics

structure WorldResult where
  id : String
  history : String
  bounds : ScientificChainTargetTransport.HistoricalBands
  inverseError : ℚ
  predictionError : ℚ
  target : Option HistoricalUQ.Interval
  nominalExclusions : List String

structure Result where
  inverse : AffineForcingWindow.Point
  heldOut : AffineForcingWindow.Point
  window : Option AffineForcingWindow.Window
  worlds : List WorldResult
  targetIntervals : List AffineProjection.Interval

def Result.retained (result : Result) : List String :=
  (result.worlds.filter fun row => row.target.isSome).map WorldResult.id

def Result.uncheckedExclusions (result : Result) : List String :=
  ((result.worlds.filter fun row => row.target.isSome).flatMap WorldResult.nominalExclusions).dedup.mergeSort

def Result.targetEnclosure (result : Result) : Option HistoricalUQ.Interval := do
  let first ← result.targetIntervals.head?
  let last ← result.targetIntervals.getLast?
  return ⟨first.1, last.2⟩

def Result.usefulness (result : Result) (maximum : ℚ) : Usefulness :=
  match result.targetEnclosure with
  | none => .emptyWorldClass
  | some band =>
    let width := band.upper - band.lower
    if width ≤ maximum then .withinLimit width else .tooWide width

def bind {hash selected source request limits bits physics}
    {checked : Checked hash selected source request limits bits}
    (investigation : CheckedInvestigation checked physics)
    {originals} (acquisitions : CheckedAcquisitions investigation originals) : Option (Option Result) := do
  let units := investigation.worlds.projection.units
  let target ← decodeBytes (inverseTarget? bits units) source limits
  if !checked.claim.jointTransport then
    guard target.isNone
    return none
  let map ← target
  let schedule := (← investigation.physics).schedule
  let stages := schedule.trace.map fun row =>
    AffineForcingWindow.Stage.mk ⟨row.stage.start, row.stage.finish⟩ row.stage.fastPoints row.next.totalError
  let forcing := investigation.forcing.projection
  let inverse ← AffineForcingWindow.pointFromStages? stages forcing.inverse.coordinate.stage forcing.inverse.coordinate.microState
    forcing.scale forcing.offset
  let heldOut ← AffineForcingWindow.pointFromStages? stages forcing.heldOut.coordinate.stage forcing.heldOut.coordinate.microState
    forcing.scale forcing.offset
  let ageWindow := (acquisitions.projection.climateProxy.filter ClimateProxy.ageWindow).map ClimateProxy.age
  let window ← ageWindow.mapM fun ages =>
    AffineForcingWindow.windowFromStages? stages ages.lower ages.upper heldOut.nominalForcing forcing.scale forcing.offset
  let response := match window with
    | none => ScientificChainTargetTransport.HeldOutForcing.point heldOut.forcingErrorUpper
    | some band => ScientificChainTargetTransport.HeldOutForcing.window ⟨band.forcingEnclosure.lower, band.forcingEnclosure.upper⟩
  let heldError := (window.map AffineForcingWindow.Window.forcingErrorUpper).getD heldOut.forcingErrorUpper
  let original := investigation.history.projection
  let observed := HistoricalUQ.observationInterval original.heldOutObservation
  let worlds := investigation.worlds.projection.worlds.mergeSort (fun a b => a.id ≤ b.id)
  let ids := worlds.map (fun world => world.history.historyId)
  guard (List.Perm ids (original.histories.map (fun row => row.1.historyId)))
  let results ← worlds.mapM fun world => do
    let (history, _) ← original.histories.find? (fun row => row.1.historyId == world.history.historyId)
    guard (world.target = map.scale * history.uplift + map.offset)
    let bounds := ScientificChainTargetTransport.transportJoint history original.inverseObservation original.heldOutObservation
      original.state.analysisInterval observed 0 0 inverse.forcingErrorUpper response
    return WorldResult.mk world.id history.historyId bounds (|history.forcingGain| * inverse.forcingErrorUpper)
      (|history.forcingGain| * heldError) (bounds.posteriorParameter.map (ScientificChainTargetTransport.affineBand map.scale map.offset))
      world.excludedBy.mergeSort
  let intervals := AffineProjection.normalize ((results.filterMap WorldResult.target).map (fun band => (band.lower, band.upper)))
  return some ⟨inverse, heldOut, window, results, intervals⟩

private def rational (value : ℚ) : Json :=
  .str (toString value.num ++ "/" ++ toString value.den)

private def interval (lower upper : ℚ) : Json :=
  Json.mkObj [("lower", rational lower), ("upper", rational upper)]

private def historicalBand (band : HistoricalUQ.Interval) : Json := interval band.lower band.upper

private def forcingBand (band : AffineForcingWindow.Interval) : Json := interval band.lower band.upper

private def pointReport (endpoint : ForcingEndpoint) (point : AffineForcingWindow.Point) (radius : ℚ)
    (enclosure : AffineForcingWindow.Interval) : Json :=
  Json.mkObj [("stage_index", toJson endpoint.coordinate.stage), ("micro_state_index", toJson endpoint.coordinate.microState),
    ("fast_state", rational endpoint.fastState), ("mapped_forcing", rational point.nominalForcing),
    ("state_time", rational point.time), ("forcing_error_upper", rational radius),
    ("forcing_enclosure", forcingBand enclosure)]

private def windowReport (window : AffineForcingWindow.Window) : Json :=
  Json.mkObj [("time_window", forcingBand window.timeWindow), ("nominal_forcing_over_window", forcingBand window.nominalForcing),
    ("forcing_time_variation_upper", rational window.forcingTimeVariationUpper),
    ("numerical_forcing_error_upper", rational window.numericalForcingErrorUpper),
    ("stages", toJson (window.stageEnclosures.map fun row => Json.mkObj [
      ("stage_index", toJson row.stageIndex), ("time", forcingBand row.time), ("nominal_forcing", forcingBand row.nominalForcing),
      ("stage_state_error_upper", rational row.stageStateErrorUpper),
      ("numerical_forcing_error_upper", rational row.numericalForcingErrorUpper),
      ("forcing_enclosure", forcingBand row.forcingEnclosure)]))]

def Result.forcingReport (result : Result) (forcing : ForcingProjection) (trajectoryError : ℚ) (accurate : Bool) : Json :=
  let heldRadius := (result.window.map AffineForcingWindow.Window.forcingErrorUpper).getD result.heldOut.forcingErrorUpper
  let heldEnclosure := (result.window.map AffineForcingWindow.Window.forcingEnclosure).getD result.heldOut.forcingEnclosure
  Json.mkObj ([("trajectory_error", rational trajectoryError), ("trajectory_accuracy_met", .bool accurate),
    ("inverse_state", pointReport forcing.inverse result.inverse result.inverse.forcingErrorUpper result.inverse.forcingEnclosure),
    ("held_out_state", pointReport forcing.heldOut result.heldOut heldRadius heldEnclosure)] ++
    result.window.toList.map (fun window => ("window", windowReport window)))

private def worldReport (world : WorldResult) : Json :=
  Json.mkObj [("world_id", .str world.id), ("history_id", .str world.history),
    ("inverse_enclosure", historicalBand world.bounds.inverse),
    ("prediction_enclosure", historicalBand world.bounds.prediction),
    ("prediction_parameter_shift", historicalBand world.bounds.predictionParameterShift),
    ("inverse_forcing_error", rational world.inverseError), ("prediction_forcing_error", rational world.predictionError),
    ("joint_inverse_and_proxy_enclosure", (world.bounds.posteriorParameter.map historicalBand).getD .null),
    ("held_out_proxy_compatible", .bool world.target.isSome), ("target_enclosure", (world.target.map historicalBand).getD .null),
    ("nominal_discriminator_exclusions", toJson world.nominalExclusions)]

def Result.targetReport (result : Result) (claim : Claim) : Json :=
  let useful := match result.usefulness claim.maximumUsefulWidth with | .withinLimit _ => true | _ => false
  Json.mkObj [("target_id", .str claim.target), ("method", .str "verified-stage-error-through-joint-affine-history/v2"),
    ("result_kind", .str "outer-enclosure"), ("worlds", toJson (result.worlds.map worldReport)),
    ("continuous_components", .arr #[]), ("possibly_retained_worlds", toJson result.retained),
    ("target_enclosure_intervals", toJson (result.targetIntervals.map fun band => Json.arr #[rational band.1, rational band.2])),
    ("target_enclosure", (result.targetEnclosure.map historicalBand).getD .null), ("task_useful_accuracy_met", .bool useful),
    ("nominal_discriminators_requiring_robust_bounds", toJson result.uncheckedExclusions)]

end GeoLean.Proof.ScientificChainPropagation

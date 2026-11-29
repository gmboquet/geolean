import GeoLean.Dynamics.AffineForcingWindowReal
import GeoLean.Proof.ScientificChainMeasurements
import GeoLean.Proof.ScientificChainDiscriminators
import GeoLean.Proof.ScientificChainTargetTransport
import GeoLean.Statistics.AffineProjection
import Lean.Data.Json

/-! Original stage and historical input transport for finite and continuous joint profiles. -/
namespace GeoLean.Proof.ScientificChainPropagation

open GeoLean.Proof.ScientificChainSource
open GeoLean.Proof.ScientificChainMeasurements
open GeoLean.Wire.Fields Lean

open GeoLean.Dynamics GeoLean.UQ GeoLean.Statistics

open GeoLean.Proof.ScientificChainTargetTransport
open GeoLean.Proof.ScientificChainDiscriminators (Conditioning Law ObservationBinding WorldBinding)

structure BandResult where
  bounds : HistoricalBands
  reportsJointBand : Bool
  inverseError : ℚ
  predictionError : ℚ

structure ComponentResult where
  original : ScientificChainContinuousAge.ComponentProjection
  transported : BandResult
  target : Option HistoricalUQ.Interval
  conditioned : Option Conditioning

structure WorldResult where
  id : String
  history : String
  transported : BandResult
  target : Option HistoricalUQ.Interval
  targetIntervals : Option (List AffineProjection.Interval)
  directConditioning : Option Conditioning
  aggregateConditioning : Option (Option HistoricalUQ.Interval)
  nominalExclusions : List String

structure Result where
  method : PropagationMethod
  discriminatorTransport : Bool
  inverse : AffineForcingWindow.Point
  heldOut : AffineForcingWindow.Point
  window : Option AffineForcingWindow.Window
  worlds : List WorldResult
  components : List ComponentResult
  targetIntervals : List AffineProjection.Interval

private def WorldResult.retained (world : WorldResult) : Bool :=
  match world.directConditioning, world.aggregateConditioning with
  | some conditioned, _ => conditioned.compatible
  | _, some domain => domain.isSome
  | none, none => world.transported.bounds.posteriorParameter.isSome

def Result.retained (result : Result) : List String :=
  (result.worlds.filter WorldResult.retained).map WorldResult.id

def Result.uncheckedExclusions (result : Result) : List String :=
  if result.discriminatorTransport then []
  else ((result.worlds.filter WorldResult.retained).flatMap WorldResult.nominalExclusions).dedup.mergeSort

private def intervalHull (ranges : List HistoricalUQ.Interval) : Option HistoricalUQ.Interval :=
  match ranges with
  | [] => none
  | first :: rest => some (rest.foldl (fun a b => ⟨min a.lower b.lower, max a.upper b.upper⟩) first)

private def normalizedTargets (ranges : List HistoricalUQ.Interval) : List AffineProjection.Interval :=
  AffineProjection.normalize (ranges.map fun band => (band.lower, band.upper))

private def targetHull (ranges : List AffineProjection.Interval) : Option HistoricalUQ.Interval := do
  let first ← ranges.head?
  let last ← ranges.getLast?
  return ⟨first.1, last.2⟩

def Result.targetEnclosure (result : Result) : Option HistoricalUQ.Interval :=
  targetHull result.targetIntervals

def Result.usefulness (result : Result) (maximum : ℚ) : Usefulness :=
  match result.targetEnclosure with
  | none => .emptyWorldClass
  | some band =>
    let width := band.upper - band.lower
    if width ≤ maximum then .withinLimit width else .tooWide width

structure ForcingInputs where
  inverse : AffineForcingWindow.Point
  heldOut : AffineForcingWindow.Point
  window : Option AffineForcingWindow.Window

def ForcingInputs.response (inputs : ForcingInputs) : HeldOutForcing :=
  match inputs.window with
  | none => .point inputs.heldOut.forcingErrorUpper
  | some band => .window ⟨band.forcingEnclosure.lower, band.forcingEnclosure.upper⟩

private def transport (method : PropagationMethod) (forcing : ForcingInputs)
    (original : HistoricalProjection) (history : HistoricalUQ.History)
    (state : HistoricalUQ.Interval) (inverseError predictionError : ℚ) : BandResult :=
  let observation := HistoricalUQ.observationInterval original.heldOutObservation
  let inverseRadius := forcing.inverse.forcingErrorUpper
  let heldOutRadius := (forcing.window.map AffineForcingWindow.Window.forcingErrorUpper).getD forcing.heldOut.forcingErrorUpper
  let propagate := if method == .marginal then transportMarginal else transportJoint
  let bounds := propagate history original.inverseObservation original.heldOutObservation
    state observation inverseError predictionError inverseRadius forcing.response
  ⟨bounds, method != .marginal || forcing.window.isSome,
     |history.forcingGain| * inverseRadius, |history.forcingGain| * heldOutRadius⟩

private def condition (bounds : BandResult) (laws : Option (List Law)) : Option (Option Conditioning) :=
  laws.mapM (ScientificChainDiscriminators.condition bounds.bounds.posteriorParameter)

private def permitted (bounds : BandResult) (checked : Option Conditioning) : Option HistoricalUQ.Interval :=
  match checked with
  | none => bounds.bounds.posteriorParameter
  | some constraint => constraint.domain

private def componentResults (method : PropagationMethod) (map : InverseTarget) (forcing : ForcingInputs)
    (original : HistoricalProjection) (history : HistoricalUQ.History) (laws : Option (List Law)) :
    Option (List ComponentResult) := do
  let some continuous := original.continuous | return []
  let selected := continuous.components.filter (fun row => row.historyId == history.historyId)
  selected.mapM fun row => do
    let transported := transport method forcing original history row.stateEnclosure continuous.integration.inverse
      continuous.integration.prediction
    let conditioned ← if method == .continuous then condition transported laws else some none
    let target := if method == .continuous then
        (permitted transported conditioned).map (affineBand map.scale map.offset)
      else none
    return ⟨row, transported, target, conditioned⟩

private def continuousWorld (world : HistoricalWorld) (components : List ComponentResult)
    (usesDiscriminators : Bool) : Option WorldResult := do
  let first ← components.head?
  let inverse ← intervalHull (components.map fun row => row.transported.bounds.inverse)
  let prediction ← intervalHull (components.map fun row => row.transported.bounds.prediction)
  let shift ← intervalHull (components.map fun row => row.transported.bounds.predictionParameterShift)
  let parameter := intervalHull (components.filterMap fun row => row.transported.bounds.posteriorParameter)
  let intervals := normalizedTargets (components.filterMap ComponentResult.target)
  let permittedDomain := if usesDiscriminators then some (intervalHull (components.filterMap fun row =>
      (row.conditioned.bind Conditioning.domain))) else none
  return ⟨world.id, world.history.historyId,
    ⟨⟨inverse, shift, prediction, parameter⟩, true, first.transported.inverseError, first.transported.predictionError⟩,
    targetHull intervals, some intervals, none, permittedDomain, world.excludedBy.mergeSort⟩

private def discriminatorRoster? (bits : Nat) (historical : HistoricalProjection) (worlds : List HistoricalWorld)
    (input : GeoLean.Wire.Value) : Option (Option (List (String × List Law))) := do
  let maps ← scaleMaps? input
  (field? maps "discriminators").mapM fun raw => do
    let bindings ← worlds.mapM fun world => do
      let (history, _) ← historical.histories.find? (fun row => row.1.historyId == world.history.historyId)
      let observations := world.comparisons.map fun comparison => ObservationBinding.mk
        comparison.observation.id comparison.observed comparison.prediction comparison.predictionSource
      return WorldBinding.mk world.id history.uplift observations
    ScientificChainDiscriminators.readRoster bits raw bindings

def bind {hash selected source request limits bits physics}
    {checked : Checked hash selected source request limits bits}
    (investigation : CheckedInvestigation checked physics)
    {originals} (acquisitions : CheckedAcquisitions investigation originals) : Option (Option Result) := do
  let units := investigation.worlds.projection.units
  let target ← decodeBytes (inverseTarget? bits units) source limits
  let original := investigation.history.projection
  let worlds := investigation.worlds.projection.worlds.mergeSort (fun a b => a.id ≤ b.id)
  let roster ← decodeBytes (discriminatorRoster? bits original worlds) source limits
  guard (roster.isSome = checked.claim.discriminatorTransport)
  let some method := checked.claim.propagation | do
    guard target.isNone
    return none
  guard (method != .continuous || original.continuous.isSome)
  let map ← target
  let schedule := (← investigation.physics).schedule
  let stages := schedule.trace.map AffineForcingWindow.traceWindowStage
  let forcing := investigation.forcing.projection
  let inverse ← AffineForcingWindow.pointFromStages? stages forcing.inverse.coordinate.stage forcing.inverse.coordinate.microState
    forcing.scale forcing.offset
  let heldOut ← AffineForcingWindow.pointFromStages? stages forcing.heldOut.coordinate.stage forcing.heldOut.coordinate.microState
    forcing.scale forcing.offset
  let ageWindow := (acquisitions.projection.climateProxy.filter ClimateProxy.ageWindow).map ClimateProxy.age
  let window ← ageWindow.mapM fun ages =>
    AffineForcingWindow.windowFromStages? stages ages.lower ages.upper heldOut.nominalForcing forcing.scale forcing.offset
  let forcing := ForcingInputs.mk inverse heldOut window
  let ids := worlds.map (fun world => world.history.historyId)
  guard (List.Perm ids (original.histories.map (fun row => row.1.historyId)))
  let results ← worlds.mapM fun world => do
    let (history, _) ← original.histories.find? (fun row => row.1.historyId == world.history.historyId)
    guard (world.target = map.scale * history.uplift + map.offset)
    let laws ← roster.mapM (fun selected => selected.lookup world.id)
    let components ← componentResults method map forcing original history laws
    let result ← match method with
      | .continuous => continuousWorld world components laws.isSome
      | .joint | .marginal => do
        let transported := transport method forcing original history original.state.analysisInterval 0 0
        let conditioned ← condition transported laws
        let candidate := if !transported.reportsJointBand && conditioned.isNone then some transported.bounds.inverse
          else permitted transported conditioned
        let target := candidate.map (affineBand map.scale map.offset)
        some ⟨world.id, history.historyId, transported, target, none, conditioned, none, world.excludedBy.mergeSort⟩
    return (result, components)
  let worldResults := results.map Prod.fst
  let components := (results.flatMap Prod.snd).mergeSort (fun a b => a.original.componentId ≤ b.original.componentId)
  let ranges := match method with
    | .joint | .marginal => (worldResults.filter WorldResult.retained).filterMap WorldResult.target
    | .continuous => components.filterMap ComponentResult.target
  return some ⟨method, roster.isSome, inverse, heldOut, window, worldResults, components, normalizedTargets ranges⟩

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

private def rangesReport (ranges : List AffineProjection.Interval) : Json :=
  toJson (ranges.map fun band => Json.arr #[rational band.1, rational band.2])

private def optionalBand (band : Option HistoricalUQ.Interval) : Json :=
  (band.map historicalBand).getD .null

private def bandFields (data : BandResult) : List (String × Json) :=
  [("inverse_enclosure", historicalBand data.bounds.inverse),
   ("prediction_enclosure", historicalBand data.bounds.prediction),
   ("prediction_parameter_shift", historicalBand data.bounds.predictionParameterShift),
   ("inverse_forcing_error", rational data.inverseError),
   ("prediction_forcing_error", rational data.predictionError)] ++
  if data.reportsJointBand then [("joint_inverse_and_proxy_enclosure", optionalBand data.bounds.posteriorParameter)] else []

private def conditionFields (domain : Option HistoricalUQ.Interval) : List (String × Json) :=
  [("discriminators_compatible", .bool domain.isSome),
   ("discriminator_conditioned_parameter_enclosure", optionalBand domain)]

private def detailedCondition (conditioned : Conditioning) : List (String × Json) :=
  conditionFields conditioned.domain ++ [("discriminator_checks", toJson (conditioned.checks.map fun row =>
    Json.mkObj [("observation_id", .str row.id), ("predicted_enclosure", historicalBand row.prediction),
      ("permitted_parameter_enclosure", optionalBand row.permitted)]))]

private def worldReport (world : WorldResult) : Json :=
  Json.mkObj ([("world_id", .str world.id), ("history_id", .str world.history),
    ("held_out_proxy_compatible", .bool world.transported.bounds.posteriorParameter.isSome),
    ("target_enclosure", optionalBand world.target),
    ("nominal_discriminator_exclusions", toJson world.nominalExclusions)] ++ bandFields world.transported ++
    world.targetIntervals.toList.map (fun bands => ("target_enclosure_intervals", rangesReport bands)) ++
    world.directConditioning.toList.flatMap detailedCondition ++ world.aggregateConditioning.toList.flatMap conditionFields)

private def componentReport (method : PropagationMethod) (row : ComponentResult) : Json :=
  let original := row.original
  let targetFields := if method == .continuous then
    [("age_mode_id", Json.str original.ageModeId), ("age_support", historicalBand original.ageInterval),
     ("state_enclosure", historicalBand original.stateEnclosure), ("posterior_weight", rational original.posteriorWeight),
     ("target_enclosure", optionalBand row.target)]
    else []
  Json.mkObj ([("component_id", .str original.componentId), ("history_id", .str original.historyId),
    ("age_enclosure", historicalBand original.ageEnclosure), ("unnormalized_mass", rational original.unnormalizedMass)] ++
    bandFields row.transported ++ targetFields ++ row.conditioned.toList.flatMap detailedCondition)

def Result.targetReport (result : Result) (claim : Claim) : Json :=
  let useful := match result.usefulness claim.maximumUsefulWidth with | .withinLimit _ => true | _ => false
  Json.mkObj ([("target_id", .str claim.target), ("method", .str result.method.name),
    ("result_kind", .str "outer-enclosure"), ("worlds", toJson (result.worlds.map worldReport)),
    ("continuous_components", toJson (result.components.map (componentReport result.method))),
    ("possibly_retained_worlds", toJson result.retained), ("target_enclosure_intervals", rangesReport result.targetIntervals),
    ("target_enclosure", optionalBand result.targetEnclosure), ("task_useful_accuracy_met", .bool useful),
    ("nominal_discriminators_requiring_robust_bounds", toJson result.uncheckedExclusions)] ++
    if result.discriminatorTransport then [("discriminator_method", .str "affine-inverse-parameter-bands/v1")] else [])

end GeoLean.Proof.ScientificChainPropagation

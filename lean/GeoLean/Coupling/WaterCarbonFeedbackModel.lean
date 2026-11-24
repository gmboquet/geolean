import GeoLean.Coupling.WaterCarbonFeedbackOriginals

/-! Original-byte projection of the model-side operands of one registered
Water–Carbon control. The verifier authenticates the original identities.
Continuous-model enclosure and signed field authority are separate premises. -/
namespace GeoLean.Coupling.WaterCarbonFeedbackModel

open GeoLean.Coupling.WaterCarbonFeedback
open GeoLean.Coupling.WaterCarbonFeedbackOriginals (Approved Original)
open GeoLean.Validation.SharedSystematicConsistency (Band)
open GeoLean.Wire GeoLean.Wire.Fields

structure Selection where
  transfer : String
  receiver : String
  configuration : String
  model : String
  baselineRequest : String
  changedRequest : String
  baselineTrajectory : String
  changedTrajectory : String

structure Originals where
  protocol : Original
  baselineRequest : Original
  changedRequest : Original
  baselineTrajectory : Original
  changedTrajectory : Original

private def Originals.pins (sources : Originals) : List String :=
  [sources.protocol.measuredDigest, sources.baselineRequest.measuredDigest, sources.changedRequest.measuredDigest,
    sources.baselineTrajectory.measuredDigest, sources.changedTrajectory.measuredDigest]

private def Selection.pins (selected : Selection) (protocol : String) : List String :=
  [protocol, selected.baselineRequest, selected.changedRequest,
    selected.baselineTrajectory, selected.changedTrajectory]

structure Run where
  horizon : Band
  opening : ℚ × ℚ
  terminal : ℚ × ℚ
  waterSamples : List (ℚ × ℚ)
  carbonSamples : List (ℚ × ℚ)
  deriving DecidableEq

structure Operands where
  controlOpening : ℚ
  peerOpening : ℚ
  baselinePeerEndpoint : ℚ
  changedPeerEndpoint : ℚ
  baseline : Run
  changed : Run
  endpointTolerance : ℚ × ℚ
  requiredResponse : Band

def Operands.candidateResponse (operands : Operands) : ℚ :=
  operands.changedPeerEndpoint - operands.baselinePeerEndpoint

private abbrev Object := List (String × Value)

private def water := "receiving-water-volume"
private def carbon := "dissolved-carbon-stock"
private def states := [water, carbon]

private def at? (value : Value) (key : String) : Option Value := do
  let .object fields := value | none
  field? fields key

private def interval? : Value → Option Band
  | .array [lower, upper] => do
    let lo ← rational? 4096 lower
    let hi ← rational? 4096 upper
    guard (lo ≤ hi)
    return (lo, hi)
  | _ => none

private def point? (value : Value) : Option ℚ := do
  let (lower, upper) ← interval? value
  guard (lower = upper)
  return lower

private def nonnegative? (value : Value) : Option ℚ := do
  let q ← rational? 4096 value
  guard (0 ≤ q)
  return q

private def statePair? (decode : Value → Option α) (controlled peer : String) (value : Value) :
    Option (α × α) := do
  let obj ← object? states value
  return (← field? obj controlled >>= decode, ← field? obj peer >>= decode)

private def control? (value : Value) : Option (ℚ × Band) := do
  let row ← object? ["initial_increment", "opposite_response"] value
  let increment ← field? row "initial_increment" >>= rational? 4096
  let response ← field? row "opposite_response" >>= interval?
  guard (increment ≠ 0 ∧ (0 < response.1 ∨ response.2 < 0))
  return (increment, response)

private def protocol? (selected : Selection) (control : String) (value : Value) :
    Option (ℚ × Band × Value × (ℚ × ℚ)) := do
  let keys := ["format", "transfer_request_sha256", "receiver_input_sha256", "configuration_sha256",
    "model_sha256", "requests", "controls", "maximum_endpoint_error"]
  let balance := at? value "maximum_baseline_balance_error"
  let fields ← object? (keys ++ if balance.isSome then ["maximum_baseline_balance_error"] else []) value
  field? fields "format" >>= literal? "scicert-water-carbon-feedback-protocol/1"
  field? fields "model_sha256" >>= literal? selected.model
  field? fields "transfer_request_sha256" >>= literal? selected.transfer
  field? fields "receiver_input_sha256" >>= literal? selected.receiver
  field? fields "configuration_sha256" >>= literal? selected.configuration
  let requests ← field? fields "requests" >>= object? ("baseline" :: states)
  field? requests "baseline" >>= literal? selected.baselineRequest
  field? requests control >>= literal? selected.changedRequest
  let controls ← field? fields "controls" >>= object? states
  let _ ← states.mapM fun name => field? controls name >>= control?
  let (increment, response) ← field? controls control >>= control?
  let bounds ← field? fields "maximum_endpoint_error" >>= object? states
  let tolerance ← statePair? nonnegative? water carbon (.object bounds)
  let bound ← field? bounds carbon
  if let some balanceBounds := balance then
    let byState ← object? states balanceBounds
    let _ ← states.mapM fun name => field? byState name >>= nonnegative?
    pure ()
  else pure ()
  return (increment, response, .object [("name", .string carbon), ("maximum_absolute_error", bound)], tolerance)

private def grid? (name : String) (horizon : Band) (value : Value) : Option (Value × List ℚ) := do
  let row ← object? ["name", "knots"] value
  field? row "name" >>= literal? name
  let knots ← field? row "knots"
  let values ← array? (rational? 4096) knots
  let first ← values.head?
  let last ← values.getLast?
  guard (horizon.1 < horizon.2 ∧ first = horizon.1 ∧ last = horizon.2)
  guard ((values.zip values.tail).all fun (left, right) => decide (left < right))
  return (knots, values)

private def samples? (name : String) (unit : List Int) (grid : Value × List ℚ) (opening : ℚ)
    (value : Value) : Option (ℚ × List (ℚ × ℚ)) := do
  let fields ← object? ["name", "unit", "knots", "values"] value
  field? fields "name" >>= literal? name
  guard (field? fields "unit" = some (.array (unit.map Value.integer)))
  guard (field? fields "knots" = some grid.1)
  let values ← field? fields "values" >>= array? (rational? 4096)
  guard (values.length = grid.2.length ∧ values.head? = some opening)
  return (← values.getLast?, grid.2.zip values)

private def orient (controlled : String) (states : ℚ × ℚ) : ℚ × ℚ :=
  if controlled = water then states else (states.2, states.1)

private def decodeRun (model requestPin : String) (horizon target : Value)
    (request trajectory : Value) : Option (Run × Value) := do
  let requestFields ← object? ["format", "model_digest", "horizon", "initial_intervals", "component_grids",
    "endpoint"] request
  field? requestFields "format" >>= literal? "scicert-multirate-enclosure-request/1"
  field? requestFields "model_digest" >>= literal? model
  guard (field? requestFields "horizon" = some horizon)
  let .object targetFields := target | none
  let targetValue ← field? requestFields "endpoint"
  let actualTarget ← object? ["name", "maximum_absolute_error"] targetValue
  guard (field? actualTarget "name" = field? targetFields "name" ∧
    field? actualTarget "maximum_absolute_error" = field? targetFields "maximum_absolute_error")
  let horizonBand ← interval? horizon
  let (initialWater, initialCarbon) ← field? requestFields "initial_intervals" >>= statePair? point? water carbon
  let grids ← field? requestFields "component_grids"
  let .array [waterGrid, carbonGrid] := grids | none
  let waterKnots ← grid? water horizonBand waterGrid
  let carbonKnots ← grid? carbon horizonBand carbonGrid
  let trial ← object? ["format", "model_digest", "request_digest", "interpolation", "components"] trajectory
  field? trial "format" >>= literal? "scicert-multirate-linear-trajectory/1"
  field? trial "model_digest" >>= literal? model
  field? trial "request_digest" >>= literal? requestPin
  field? trial "interpolation" >>= literal? "continuous-linear-per-component"
  let .array [waterRow, carbonRow] ← field? trial "components" | none
  let (endWater, waterSamples) ← samples? water [3, 0, 0, 0, 0, 0, 0] waterKnots initialWater waterRow
  let (endCarbon, carbonSamples) ← samples? carbon [0, 1, 0, 0, 0, 0, 0] carbonKnots initialCarbon carbonRow
  return (⟨horizonBand, (initialWater, initialCarbon), (endWater, endCarbon), waterSamples, carbonSamples⟩, grids)

private def project (chosen : Value) (selected : Selection) (sources : Originals) (limits : Limits) :
    Option Operands := do
  let .string control ← at? chosen "perturbed_state" | none
  let fieldIncrement ← at? chosen "registered_initial_increment" >>= rational? 4096
  let horizon ← at? chosen "window"
  let (increment, response, carbonLimit, tolerance) ←
    decodeBytes (protocol? selected control) sources.protocol.bytes limits
  guard (increment = fieldIncrement)
  let baselineRequest ← decodeBytes some sources.baselineRequest.bytes limits
  let changedRequest ← decodeBytes some sources.changedRequest.bytes limits
  let baselineTrajectory ← decodeBytes some sources.baselineTrajectory.bytes limits
  let changedTrajectory ← decodeBytes some sources.changedTrajectory.bytes limits
  let (baseline, baselineGrids) ← decodeRun selected.model selected.baselineRequest horizon carbonLimit
    baselineRequest baselineTrajectory
  let (changed, changedGrids) ← decodeRun selected.model selected.changedRequest horizon carbonLimit
    changedRequest changedTrajectory
  guard (baselineGrids = changedGrids)
  let baseStart := orient control baseline.opening
  let newStart := orient control changed.opening
  guard (newStart.1 = baseStart.1 + increment ∧ newStart.2 = baseStart.2)
  return ⟨baseStart.1, baseStart.2, (orient control baseline.terminal).2,
    (orient control changed.terminal).2, baseline, changed, tolerance, response⟩

structure Checked {approved : Approved} {fieldSelection measurement : Original} {limits : Limits}
    (field : WaterCarbonFeedbackOriginals.Checked approved fieldSelection measurement limits)
    (selected : Selection) (sources : Originals) where
  operands : Operands
  originalPins : sources.pins = selected.pins approved.protocol
  exactOperands : project field.selectedValue selected sources limits = some operands

inductive Failure where
  | originalMismatch | modelPairRejected
  deriving DecidableEq, Repr

def check {approved : Approved} {fieldSelection measurement : Original} {limits : Limits}
    (field : WaterCarbonFeedbackOriginals.Checked approved fieldSelection measurement limits)
    (selected : Selection) (sources : Originals) : Except Failure (Checked field selected sources) :=
  if authenticated : sources.pins = selected.pins approved.protocol ∧ sources.pins.Nodup ∧
      (sources.pins ++ [selected.model, selected.transfer, selected.receiver, selected.configuration]).all
        Graph.digestSyntax = true then
    match exact : project field.selectedValue selected sources limits with
    | none => .error .modelPairRejected
    | some operands => .ok ⟨operands, authenticated.1, exact⟩
  else .error .originalMismatch

def Checked.decisionWithoutEnclosure {approved : Approved} {fieldSelection measurement : Original}
    {limits : Limits} {field : WaterCarbonFeedbackOriginals.Checked approved fieldSelection measurement limits}
    {selected sources} (checked : Checked field selected sources) :=
  responseDecision field.projected.initial
    (field.projected.criteria checked.operands.controlOpening checked.operands.peerOpening)
    field.projected.observed checked.operands.candidateResponse none

theorem Checked.withoutEnclosure_ne_within {approved : Approved} {fieldSelection measurement : Original}
    {limits : Limits} {field : WaterCarbonFeedbackOriginals.Checked approved fieldSelection measurement limits}
    {selected sources} (checked : Checked field selected sources) :
    checked.decisionWithoutEnclosure ≠ .within := by
  unfold Checked.decisionWithoutEnclosure responseDecision
  dsimp
  split <;> decide

end GeoLean.Coupling.WaterCarbonFeedbackModel

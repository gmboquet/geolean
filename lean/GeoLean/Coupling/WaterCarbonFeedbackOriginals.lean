import GeoLean.Coupling.WaterCarbonFeedbackDecision
import GeoLean.Wire.Fields
import GeoLean.Wire.Graph.EnvelopeTypes

/-! Original-byte admission for the registered Water–Carbon paired field
observation. The verifier supplies current, independently authenticated
original byte identities and the adopted calibration roster. -/
namespace GeoLean.Coupling.WaterCarbonFeedbackOriginals

open GeoLean.Coupling.WaterCarbonFeedback
open GeoLean.Validation.SharedSystematicConsistency (Band realBand)
open GeoLean.Wire GeoLean.Wire.Fields

structure Original where
  measuredDigest : String
  bytes : List UInt8

/-- Apply a new projection using a retained equation for the same original
byte decoder, without reevaluating the parser. -/
theorem decodeUsing {α : Type} {original : Original} {limits : Limits} {value : Value}
    (decoded : decodeBytes some original.bytes limits = some value) (project : Value → Option α) :
    decodeBytes project original.bytes limits = project value := by
  unfold decodeBytes at decoded ⊢
  cases parsed : parseBytes original.bytes limits with
  | error reason =>
      simp only [parsed] at decoded
      contradiction
  | ok actual =>
      simp only [parsed] at decoded
      exact congrArg project (Option.some.inj decoded)

structure Approved where
  selection : String
  measurement : String
  protocol : String
  series : String
  procedure : String
  worksheet : String
  observer : String
  basis : List (String × String)

structure Projection (channels : Nat) where
  initial : InitialPair
  baseline : Endpoint (Fin channels)
  changed : Endpoint (Fin channels)
  baselineControlError : ℚ
  baselinePeerError : ℚ
  appliedIncrement : Band
  peerDrift : ℚ
  maximumSpread : ℚ
  maximumWidth : ℚ
  maximumResponseError : ℚ

def Projection.observed (pair : Projection channels) : Band :=
  pairedBand pair.baseline pair.changed

def Projection.criteria (pair : Projection channels) (controlOpening peerOpening : ℚ) :
    FeedbackCriteria :=
  ⟨(controlOpening - pair.baselineControlError, controlOpening + pair.baselineControlError),
   (peerOpening - pair.baselinePeerError, peerOpening + pair.baselinePeerError),
   pair.appliedIncrement, pair.peerDrift, pair.maximumSpread, pair.maximumWidth, pair.maximumResponseError⟩

private abbrev Object := List (String × Value)

private def water := "receiving-water-volume"
private def carbon := "dissolved-carbon-stock"
private def individualLimits := ["maximum_prediction_spread", "maximum_observation_width",
  "maximum_absolute_response_error", "maximum_applied_increment_error", "maximum_peer_drift"]
private def contextKeys := ["compartment", "time_datum", "window", "feedback_protocol_sha256",
  "perturbed_state", "response_state", "registered_initial_increment", "perturbed_state_unit", "response_unit",
  "baseline_episode_id", "perturbed_episode_id", "measurement_series_sha256", "measurement_procedure_sha256"]

private def text? : Value → Option String
  | .string text => if text.isEmpty then none else some text
  | _ => none

private def nonnegative? (value : Value) : Option ℚ := do
  let q ← rational? 4096 value
  guard (0 ≤ q)
  return q

private def reading? : Value → Option Band
  | .array [lower, upper] => do
    let lo ← nonnegative? lower
    let hi ← nonnegative? upper
    guard (lo ≤ hi)
    return (lo, hi)
  | _ => none

private def window? : Value → Option Unit
  | .array [start, finish] => do
    let lo ← rational? 4096 start
    let hi ← rational? 4096 finish
    guard (lo < hi)
  | _ => none

private def initial? (decode : Value → Option α) (controlled peer : String) (value : Value) :
    Option (α × α) := do
  let fields ← object? [water, carbon] value
  return (← field? fields controlled >>= decode, ← field? fields peer >>= decode)

private def labels (basis : List (String × String)) : List String := basis.map Prod.fst

private def matchesBasis (basis : List (String × String)) (value : Value) : Option Unit := do
  let fields ← object? (labels basis) value
  let _ ← basis.mapM fun (name, digest) => field? fields name >>= literal? digest
  return ()

private def episode? (basis : List (String × String)) (controlled peer : String) (value : Value) :
    Option (Band × Band × Endpoint (Fin basis.length)) := do
  let fields ← object? ["initial_state_intervals", "response_endpoint_interval",
    "shared_endpoint_error_amplitudes"] value
  let (control, other) ← field? fields "initial_state_intervals" >>= initial? reading? controlled peer
  let endpoint ← field? fields "response_endpoint_interval" >>= reading?
  let loadings ← field? fields "shared_endpoint_error_amplitudes" >>= object? (labels basis)
  let values ← (labels basis).mapM fun name => field? loadings name >>= rational? 4096
  if length : values.toArray.size = basis.length then
    let vector : Vector ℚ basis.length := ⟨values.toArray, length⟩
    return (control, other, ⟨endpoint, vector.get⟩)
  else none

private def sameField (selection measurement : Object) (name : String) : Option Unit := do
  let chosen ← field? selection name
  let measured ← field? measurement name
  guard (chosen = measured)

def decodePair (approved : Approved) (selected observed : Value) :
    Option (Projection approved.basis.length) := do
  let selection ← object? (["format", "field_observer", "maximum_baseline_initial_error",
    "shared_calibration_basis"] ++ individualLimits ++ contextKeys) selected
  let measurement ← object? (["format", "collected_at", "source_original_sha256", "baseline",
    "perturbed"] ++ contextKeys) observed
  field? selection "format" >>= literal? "scicert-water-carbon-feedback-observation-selection/1"
  field? measurement "format" >>= literal? "scicert-water-carbon-feedback-paired-measurement/1"
  let _ ← contextKeys.mapM (sameField selection measurement)
  field? selection "feedback_protocol_sha256" >>= literal? approved.protocol
  field? selection "measurement_series_sha256" >>= literal? approved.series
  field? selection "measurement_procedure_sha256" >>= literal? approved.procedure
  field? measurement "source_original_sha256" >>= literal? approved.worksheet
  field? selection "field_observer" >>= literal? approved.observer
  let _ ← field? selection "compartment" >>= text?
  let _ ← field? selection "time_datum" >>= text?
  field? selection "window" >>= window?
  let .integer collectedAt ← field? measurement "collected_at" | none
  guard (0 ≤ collectedAt)
  let baselineID ← field? selection "baseline_episode_id" >>= text?
  let changedID ← field? selection "perturbed_episode_id" >>= text?
  guard (baselineID ≠ changedID)
  let control ← field? selection "perturbed_state" >>= text?
  let peer ← field? selection "response_state" >>= text?
  guard ((control = water ∧ peer = carbon) ∨ (control = carbon ∧ peer = water))
  field? selection "perturbed_state_unit" >>= literal? (if control = water then "m3" else "kg-C")
  field? selection "response_unit" >>= literal? (if peer = water then "m3" else "kg-C")
  field? selection "shared_calibration_basis" >>= matchesBasis approved.basis
  let increment ← field? selection "registered_initial_increment" >>= rational? 4096
  let appliedError ← field? selection "maximum_applied_increment_error" >>= nonnegative?
  guard (appliedError < |increment|)
  let (baseControlError, basePeerError) ←
    field? selection "maximum_baseline_initial_error" >>= initial? nonnegative? control peer
  let (baseControl, basePeer, baseline) ← field? measurement "baseline" >>= episode? approved.basis control peer
  let (changedControl, changedPeer, changed) ← field? measurement "perturbed" >>= episode? approved.basis control peer
  return {
    initial := ⟨baseControl, basePeer, changedControl, changedPeer⟩
    baseline, changed
    baselineControlError := baseControlError
    baselinePeerError := basePeerError
    appliedIncrement := (increment - appliedError, increment + appliedError)
    peerDrift := ← field? selection "maximum_peer_drift" >>= nonnegative?
    maximumSpread := ← field? selection "maximum_prediction_spread" >>= nonnegative?
    maximumWidth := ← field? selection "maximum_observation_width" >>= nonnegative?
    maximumResponseError := ← field? selection "maximum_absolute_response_error" >>= nonnegative?
  }

structure Checked (approved : Approved) (selection measurement : Original) (limits : Limits) where
  projected : Projection approved.basis.length
  selectedValue : Value
  measuredValue : Value
  selectionPin : selection.measuredDigest = approved.selection
  measurementPin : measurement.measuredDigest = approved.measurement
  selectionDecoded : decodeBytes some selection.bytes limits = some selectedValue
  measurementDecoded : decodeBytes some measurement.bytes limits = some measuredValue
  exactPair : decodePair approved selectedValue measuredValue = some projected

inductive Failure where
  | identityMismatch | selectionRejected | measurementRejected | pairMismatch
  deriving DecidableEq, Repr

def check (approved : Approved) (selection measurement : Original) (limits : Limits) :
    Except Failure (Checked approved selection measurement limits) :=
  if pins : selection.measuredDigest = approved.selection ∧ measurement.measuredDigest = approved.measurement ∧
      ([approved.selection, approved.measurement, approved.protocol, approved.series, approved.procedure,
        approved.worksheet] ++ approved.basis.map Prod.snd).all Graph.digestSyntax = true ∧
      (labels approved.basis).Nodup ∧ (labels approved.basis).all (fun name => !name.isEmpty) = true ∧
      !approved.observer.isEmpty = true then
    match selected : decodeBytes some selection.bytes limits with
    | none => .error .selectionRejected
    | some selectionValue =>
      match measured : decodeBytes some measurement.bytes limits with
      | none => .error .measurementRejected
      | some measurementValue =>
        match exact : decodePair approved selectionValue measurementValue with
        | none => .error .pairMismatch
        | some pair => .ok ⟨pair, selectionValue, measurementValue, pins.1, pins.2.1, selected, measured, exact⟩
  else .error .identityMismatch

theorem Checked.originals {approved selection measurement limits}
    (checked : Checked approved selection measurement limits) :
    Grammar.ByteDocument selection.bytes checked.selectedValue ∧
      Grammar.Admissible limits selection.bytes checked.selectedValue ∧
      Grammar.ByteDocument measurement.bytes checked.measuredValue ∧
      Grammar.Admissible limits measurement.bytes checked.measuredValue ∧
      decodePair approved checked.selectedValue checked.measuredValue = some checked.projected := by
  obtain ⟨_, document, admissible, same⟩ := decodeBytes_sound checked.selectionDecoded
  obtain ⟨_, measuredDocument, measuredAdmissible, measuredSame⟩ := decodeBytes_sound checked.measurementDecoded
  simp only [Option.some.injEq] at same measuredSame
  exact ⟨same ▸ document, same ▸ admissible, measuredSame ▸ measuredDocument,
    measuredSame ▸ measuredAdmissible, checked.exactPair⟩

theorem Checked.observation_sound {approved selection measurement limits}
    (checked : Checked approved selection measurement limits) {before after : ℝ}
    (beforeEnclosed : before ∈ realBand checked.projected.baseline.reading)
    (afterEnclosed : after ∈ realBand checked.projected.changed.reading)
    (shared : Fin approved.basis.length → ℝ) (normalized : ∀ channel, |shared channel| ≤ 1) :
    checked.projected.changed.realized after shared - checked.projected.baseline.realized before shared ∈
      realBand checked.projected.observed :=
  pairedBand_sound _ _ beforeEnclosed afterEnclosed shared normalized

end GeoLean.Coupling.WaterCarbonFeedbackOriginals

import GeoLean.Wire.Fields
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Exact arithmetic for the registered, unquoted PROMICE monthly CSV control.
    The observation is a retained file cell and the prediction is the original
    candidate's weighted temperature polynomial under the frozen operator. -/
namespace GeoLean.Validation.PromiceHeldOut
open GeoLean.Wire

private def field? (key : String) : Value → Option Value
  | .object fields => Fields.field? fields key
  | _ => none

private def text? : Value → Option String
  | .string text => some text
  | _ => none

private def textField? (doc : Value) (key : String) : Option String :=
  field? key doc >>= text?

private def rational? := Fields.rational? 256

private def number? (doc : Value) (key : String) : Option ℚ :=
  field? key doc >>= rational?

private def entries? (doc : Value) (key : String) : Option (List Value) :=
  field? key doc >>= Fields.array? some

private def only? : List α → Option α
  | [entry] => some entry
  | _ => none

private def splitChars (separator : Char) : List Char → List Char → List (List Char) → List (List Char)
  | [], cell, done => (cell.reverse :: done).reverse
  | c :: tail, cell, done =>
    if c = separator then splitChars separator tail [] (cell.reverse :: done)
    else splitChars separator tail (c :: cell) done

private def stationRecord? (line : List Char) : Option (String × String) := do
  let key := line.takeWhile (fun c => c != ',')
  guard (!key.isEmpty)
  let ',' :: values := line.drop key.length | none
  return (String.mk key, String.mk values)

/-- Read the complete original station CSV in the registered unquoted ASCII
    profile. Each returned value string retains every byte after the first comma. -/
def stationFromBytes? (bytes : List UInt8) : Option (String × List (String × String)) := do
  guard (bytes.length ≤ 256000 ∧ bytes.getLast? = some 10)
  guard (bytes.all (fun byte => byte == 10 || (32 ≤ byte && byte ≤ 126 && byte != 34)))
  let lines := (splitChars '\n' (bytes.map (fun byte => Char.ofNat byte.toNat)) [] []).dropLast
  guard (1 < lines.length ∧ lines.length ≤ 1024)
  guard (lines.all (fun line => !line.isEmpty && line.length ≤ 4096))
  let header :: records := lines | none
  let parsed ← records.mapM stationRecord?
  return (String.mk header, parsed)

private def decimal? (cell : List Char) : Option ℚ := do
  let (negative, digits) := match cell with
    | '-' :: digits => (true, digits)
    | digits => (false, digits)
  let [integral, fractional] := splitChars '.' digits [] [] | none
  let whole ← NumericText.unsigned? integral
  guard (!fractional.isEmpty && fractional.all (fun c => decide ('0' ≤ c ∧ c ≤ '9')))
  let part := Grammar.DecimalValue fractional
  let result : ℚ := (whole : ℚ) + (part : ℚ) / (10 ^ fractional.length : ℚ)
  return if negative then -result else result

/-- Records retain the first cell and the remaining bytes of each original line. -/
def stationCell? (header : String) (records : List (String × String)) (date column : String) : Option ℚ := do
  let columns := splitChars ',' header.toList [] []
  guard (columns.head? = some "time".toList)
  let tail := columns.drop 1
  let (index, _) ← only? ((List.zip (List.range tail.length) tail).filter (fun p => p.2 == column.toList))
  let (_, line) ← only? (records.filter (fun row => row.1 == date))
  let cells := splitChars ',' line.toList [] []
  guard (cells.length = tail.length)
  decimal? (← cells[index]?)

private def scenarioPrediction? (coordinate : List ℚ) (scenario : Value) : Option (ℚ × ℚ) := do
  let weight ← number? scenario "weight"
  guard (0 < weight)
  let bounds ← field? "error_bounds" scenario >>= Fields.object?
    ["distribution", "sampling", "discretization", "solver", "surrogate", "numerical"]
  guard (bounds.all (fun row => number? row.2 "bound" == some 0))
  let fields ← field? "candidate" scenario >>= field? "fields"
  let terms ← entries? (← field? "temperature" fields) "terms"
  guard (terms.length ≤ 10000)
  let contributions ← terms.mapM fun term => do
    let coefficient ← number? term "coefficient"
    let powers ← field? "powers" term >>= Fields.array? (Fields.natural? 64)
    guard (powers.length = coordinate.length)
    return coefficient * (List.zipWith (fun axis exponent => axis ^ exponent) coordinate powers).prod
  return (weight, 40 * contributions.sum - 30)

private def heldOutRow? (header : String) (records : List (String × String)) (sourceKey column : String) (scenarios : List Value)
    (observation published : Value) : Option (String × String × ℚ) := do
  let id ← textField? observation "id"
  let locator ← field? "source_locator" observation
  let date ← textField? locator "row_key"
  guard (textField? observation "origin" = some "real" ∧ textField? observation "qoi" = some "temperature" ∧
    textField? observation "unit" = some "degrees_C" ∧ textField? observation "source_digest" = some sourceKey ∧
    textField? locator "row_key_column" = some "time" ∧ textField? locator "column" = some column)
  let measured ← stationCell? header records date column
  guard (number? observation "value" = some measured ∧ number? observation "scale" = some 40 ∧
    number? observation "offset" = some (-30))
  let discrepancyModel ← field? "structural_discrepancy" observation
  guard (number? observation "tolerance" = some 0 ∧ number? observation "measurement_uncertainty" = some 0 ∧
    number? discrepancyModel "bound" = some 0)
  let coordinate ← field? "coordinate" observation >>= Fields.array? rational?
  guard (coordinate.length = 4)
  guard (coordinate.all (fun x => decide (0 ≤ x ∧ x ≤ 1)))
  let estimates ← scenarios.mapM (scenarioPrediction? coordinate)
  guard ((estimates.map Prod.fst).sum = 1)
  let mean : ℚ := (estimates.map fun (w, p) => w * p).sum
  let distance := if measured ≥ mean then measured - mean else mean - measured
  guard (0 < distance)
  let publishedEstimates ← field? "scenario_predictions" published >>= Fields.array? rational?
  let .bool false ← field? "agreement" published | none
  guard (textField? published "id" = some id ∧ publishedEstimates = estimates.map Prod.snd ∧
    number? published "observed_value" = some measured ∧ number? published "predictive_mean" = some mean ∧
    number? published "absolute_discrepancy" = some distance ∧ number? published "total_allowance" = some 0)
  return (date, id, distance)

/-- Recompute every registered DY2 hold-out row and its disagreement with the candidate. -/
def replay? (execution candidate manifest report : Value) (header : String) (records : List (String × String)) :
    Option (List (String × ℚ)) := do
  let control ← field? "real_control" execution
  let targets ← field? "targets" execution
  let policy ← field? "real_negative_control" targets
  let identity ← field? "identity" execution
  let protocol ← textField? identity "digest"
  let controlId ← textField? control "control_id"
  let .bool false ← field? "positive_credit" policy | none
  guard (controlId = "promice-cen-dy2-2020-v40.1/1" ∧ textField? report "control_id" = some controlId ∧
    textField? report "protocol_digest" = some protocol ∧ textField? control "expected_outcome" = some "REJECTED" ∧
    textField? policy "expected_decision" = some "REJECTED" ∧ number? policy "measurement_allowance" = some 0 ∧
    number? policy "structural_discrepancy_allowance" = some 0 ∧ number? policy "observation_tolerance" = some 0)
  let data ← field? "dataset" manifest
  let selection ← field? "selection" manifest
  guard (textField? data "persistent_id" = textField? control "dataset_persistent_id" ∧
    textField? data "version" = textField? control "dataset_version" ∧
    textField? selection "unit" = some "degrees_C" ∧ textField? selection "calibration_station" = some "CEN" ∧
    textField? selection "validation_station" = some "DY2" ∧
    textField? selection "observation_operator" = some "degrees_C = 40 * normalized_temperature - 30")
  let column ← textField? selection "variable"
  let dates ← field? "dates" selection >>= Fields.array? text?
  guard (column = "t_u" ∧ dates = ["2020-01-01", "2020-07-01"])
  let sources ← entries? manifest "sources"
  let station ← only? (sources.filter (fun source => textField? source "filename" == some "DY2_month.csv"))
  let sourceKey ← textField? station "digest"
  guard (textField? station "format" = some "csv" ∧ textField? station "role" = some "observations")
  let outcome ← field? "outcome" report
  let .bool false ← field? "real_verification_passed" outcome | none
  let expected ← field? "expected_held_out_observations" control >>= Fields.natural? 100
  let publishedCount ← field? "held_out_observation_count" outcome >>= Fields.natural? 100
  let expectedAgreements ← field? "expected_held_out_agreements" control >>= Fields.natural? 100
  let publishedAgreements ← field? "held_out_agreement_count" outcome >>= Fields.natural? 100
  guard (textField? outcome "status" = some "REJECTED" ∧ dates.length = expected ∧ expected = publishedCount ∧
    expectedAgreements = 0 ∧ publishedAgreements = 0)
  let observations ← entries? candidate "observations"
  let predictions ← entries? outcome "predictions"
  let scenarios ← entries? (← field? "uq" candidate) "scenarios"
  let validation := observations.filter (fun row => textField? row "partition" == some "validation")
  let reported := predictions.filter (fun row => textField? row "partition" == some "validation")
  guard (validation.length = expected ∧ reported.length = expected ∧ 0 < scenarios.length ∧ scenarios.length ≤ 100)
  let checked ← (List.zip validation reported).mapM fun (measured, predicted) =>
    heldOutRow? header records sourceKey column scenarios measured predicted
  guard (checked.map Prod.fst = dates)
  return checked.map Prod.snd

private def originalValue? := Fields.decodeBytes (some : Value → Option Value)

private theorem originalValue_sound {bytes limits value}
    (accepted : originalValue? bytes limits = some value) :
    Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value := by
  obtain ⟨decoded, grammar, admitted, equal⟩ := Fields.decodeBytes_sound accepted
  cases equal
  exact ⟨grammar, admitted⟩

/-- Decode all five original payloads before running the registered adverse
    calculation. The caller authenticates their identities and release scope. -/
def replayFromOriginals? (execution candidate manifest station report : List UInt8) (limits : Limits) :
    Option (List (String × ℚ)) := do
  let executionValue ← originalValue? execution limits
  let candidateValue ← originalValue? candidate limits
  let manifestValue ← originalValue? manifest limits
  let reportValue ← originalValue? report limits
  let (header, records) ← stationFromBytes? station
  replay? executionValue candidateValue manifestValue reportValue header records

/-- A successful original replay uses grammatical, bounded JSON documents and
    the station roster decoded from the supplied CSV bytes. -/
theorem replayFromOriginals_inputs {execution candidate manifest station report limits rows}
    (accepted : replayFromOriginals? execution candidate manifest station report limits = some rows) :
    ∃ executionValue candidateValue manifestValue reportValue header records,
      (Grammar.ByteDocument execution executionValue ∧ Grammar.Admissible limits execution executionValue) ∧
      (Grammar.ByteDocument candidate candidateValue ∧ Grammar.Admissible limits candidate candidateValue) ∧
      (Grammar.ByteDocument manifest manifestValue ∧ Grammar.Admissible limits manifest manifestValue) ∧
      (Grammar.ByteDocument report reportValue ∧ Grammar.Admissible limits report reportValue) ∧
      stationFromBytes? station = some (header, records) ∧
      replay? executionValue candidateValue manifestValue reportValue header records = some rows := by
  unfold replayFromOriginals? at accepted
  obtain ⟨executionValue, readExecution, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨candidateValue, readCandidate, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨manifestValue, readManifest, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨reportValue, readReport, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨⟨header, records⟩, readStation, replayed⟩ := Option.bind_eq_some_iff.mp accepted
  exact ⟨executionValue, candidateValue, manifestValue, reportValue, header, records,
    originalValue_sound readExecution, originalValue_sound readCandidate, originalValue_sound readManifest,
    originalValue_sound readReport, readStation, replayed⟩

/-- Identities independently measured by the selector from the manifest bytes
    and the candidate's canonical protocol and ensemble projections. -/
structure AdoptedCriterionPins where
  manifestDigest : String
  protocolDigest : String
  ensembleDigest : String

/-- Check the separately selected zero-additional-allowance criterion. The
    caller authenticates the criterion and measures the candidate projections. -/
def adoptedZeroCriterion? (pins : AdoptedCriterionPins) (manifestLength : Nat)
    (criterion : Value) : Option Unit := do
  let request ← Fields.object?
    ["format", "manifest", "protocol_sha256", "ensemble_sha256", "allowances"] criterion
  Fields.literal? "scicert-promice-observation-control-request/1" (← Fields.field? request "format")
  Fields.literal? pins.protocolDigest (← Fields.field? request "protocol_sha256")
  Fields.literal? pins.ensembleDigest (← Fields.field? request "ensemble_sha256")
  let manifest ← Fields.field? request "manifest" >>= Fields.object? ["sha256", "bytes"]
  Fields.literal? pins.manifestDigest (← Fields.field? manifest "sha256")
  let length ← Fields.field? manifest "bytes" >>= Fields.natural? manifestLength
  guard (length = manifestLength)
  let allowances ← Fields.field? request "allowances" >>= Fields.object?
    ["interpretation", "unit", "measurement_uncertainty", "structural_discrepancy", "tolerance"]
  Fields.literal? "negative-control-zero-extra/v1" (← Fields.field? allowances "interpretation")
  Fields.literal? "delta_degrees_C" (← Fields.field? allowances "unit")
  for key in ["measurement_uncertainty", "structural_discrepancy", "tolerance"] do
    Fields.literal? "0/1" (← Fields.field? allowances key)

/-- Read the original adopted criterion before the adverse replay. All digests
    are supplied from the same verifier-selected candidate and release scope. -/
def replayWithAdoptedCriterion? (pins : AdoptedCriterionPins)
    (criterion execution candidate manifest station report : List UInt8) (limits : Limits) :
    Option (List (String × ℚ)) := do
  let original ← originalValue? criterion limits
  adoptedZeroCriterion? pins manifest.length original
  replayFromOriginals? execution candidate manifest station report limits

/-- A successful replay checks the exact original adoption bytes for the
    manifest and candidate projections before using the zero-allowance rule. -/
theorem replayWithAdoptedCriterion_inputs {pins criterion execution candidate manifest station report limits rows}
    (accepted : replayWithAdoptedCriterion? pins criterion execution candidate manifest station report limits =
      some rows) :
    ∃ original, Grammar.ByteDocument criterion original ∧ Grammar.Admissible limits criterion original ∧
      adoptedZeroCriterion? pins manifest.length original = some () ∧
      replayFromOriginals? execution candidate manifest station report limits = some rows := by
  unfold replayWithAdoptedCriterion? at accepted
  obtain ⟨original, decoded, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨checked, selection, replayed⟩ := Option.bind_eq_some_iff.mp accepted
  cases checked
  obtain ⟨document, admissible⟩ := originalValue_sound decoded
  exact ⟨original, document, admissible, selection, replayed⟩

/-- The host measures these roots for the selected W52 demonstration. The
criterion pins also select the original manifest, protocol and ensemble. -/
structure W52PromicePins extends AdoptedCriterionPins where
  inventoryDigest : String
  candidateDigest : String
  retainedReplayDigest : String

/-- This original observation wire supplies one registered temperature control. -/
def W52PromiceScope (pins : W52PromicePins) (source : Value) : Prop :=
  textField? source "format" = some "scicert-w52-pilot-demonstration-source/0.1" ∧
  textField? source "protocol_version" = some "w52-w46-original-byte-real-demonstration/v2" ∧
  textField? source "case_id" = some "FLOODING" ∧
  textField? source "regime_cell" = some "pluvial_fluvial_and_groundwater" ∧
  textField? source "inventory_sha256" = some pins.inventoryDigest ∧
  textField? source "candidate_sha256" = some pins.candidateDigest ∧
  textField? source "source_manifest_sha256" = some pins.manifestDigest ∧
  textField? source "retained_replay_sha256" = some pins.retainedReplayDigest

instance (pins : W52PromicePins) (source : Value) : Decidable (W52PromiceScope pins source) := by
  unfold W52PromiceScope
  infer_instance

/-- Check the source coordinate and roots before replaying any original
observations. Authentication and the remaining source fields are host obligations. -/
def w52PromiceSource? (pins : W52PromicePins) (source : List UInt8) (limits : Limits) : Option Value := do
  let decoded ← originalValue? source limits
  if W52PromiceScope pins decoded then some decoded else none

theorem w52PromiceSource_inputs {pins source limits decoded}
    (accepted : w52PromiceSource? pins source limits = some decoded) :
    Grammar.ByteDocument source decoded ∧ Grammar.Admissible limits source decoded ∧
      W52PromiceScope pins decoded := by
  unfold w52PromiceSource? at accepted
  obtain ⟨value, read, selected⟩ := Option.bind_eq_some_iff.mp accepted
  split at selected
  · rename_i selection
    cases selected
    obtain ⟨document, admissible⟩ := originalValue_sound read
    exact ⟨document, admissible, selection⟩
  · cases selected

/-- Replay the adopted adverse control at its original W52 coordinate. -/
def replayW52Promice? (pins : W52PromicePins)
    (source criterion execution candidate manifest station report : List UInt8) (limits : Limits) :
    Option (List (String × ℚ)) := do
  let _ ← w52PromiceSource? pins source limits
  replayWithAdoptedCriterion? pins.toAdoptedCriterionPins criterion execution candidate manifest station report limits

theorem replayW52Promice_inputs {pins source criterion execution candidate manifest station report limits rows}
    (accepted : replayW52Promice? pins source criterion execution candidate manifest station report limits =
      some rows) :
    ∃ decoded, Grammar.ByteDocument source decoded ∧ Grammar.Admissible limits source decoded ∧
      W52PromiceScope pins decoded ∧
      replayWithAdoptedCriterion? pins.toAdoptedCriterionPins
        criterion execution candidate manifest station report limits = some rows := by
  unfold replayW52Promice? at accepted
  obtain ⟨decoded, selected, replayed⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨document, admissible, selection⟩ := w52PromiceSource_inputs selected
  exact ⟨decoded, document, admissible, selection, replayed⟩

theorem eachDiscrepancyPositive {rows : List (String × ℚ)}
    (checked : rows.all (fun row => decide (0 < row.2)) = true) :
    ∀ row ∈ rows, 0 < row.2 := by
  intro row present
  exact of_decide_eq_true (List.all_eq_true.mp checked row present)

#print axioms replayWithAdoptedCriterion_inputs
#print axioms w52PromiceSource_inputs
#print axioms replayW52Promice_inputs
#print axioms replayFromOriginals_inputs
#print axioms eachDiscrepancyPositive

end GeoLean.Validation.PromiceHeldOut

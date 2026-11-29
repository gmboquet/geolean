import GeoLean.RiverFormation.R03.SnapshotEnclosure
import GeoLean.Wire.Fields
import GeoLean.Wire.Graph.EnvelopeTypes

/-! Exact replay of original and dated finite R03 route comparisons.
The host measures and selects original digests. Survey and model payloads are opaque here. -/

namespace GeoLean.RiverFormation.R03.RouteOriginals

open GeoLean.Wire GeoLean.Wire.Fields
open SnapshotEnclosure

structure Original where
  measuredDigest : String
  bytes : List UInt8

structure Documents where
  request : Original
  chart : Original
  forecast : Original
  before : Original
  after : Original
  report : Original
  supporting : List Original

def Documents.inputs (documents : Documents) : List Original :=
  [documents.request, documents.chart, documents.forecast, documents.before, documents.after]

def Documents.all (documents : Documents) : List Original :=
  documents.inputs ++ [documents.report] ++ documents.supporting

def Documents.pins (documents : Documents) : List String := documents.all.map Original.measuredDigest

def Documents.original? (documents : Documents) (pin : String) : Option Original :=
  ([documents.chart, documents.forecast, documents.before, documents.after] ++ documents.supporting).find?
    (fun original => original.measuredDigest == pin)

structure Limits where
  wire : Wire.Limits := {}
  timeBits : Nat := 4096

structure Scope where
  reach : String
  horizontalDatum : String
  verticalDatum : String
  epoch : String
  deriving DecidableEq

private structure RegisteredChart where
  scope : Scope
  chart : Chart

structure SurveyPins where
  survey : String
  registration : String
  deriving DecidableEq

private structure PinnedObservation (chart : Chart) where
  original : SurveyPins
  observed : Observation chart

private structure PinnedForecast (chart : Chart) where
  forecast : Forecast chart
  model : String
  information : Option String

structure IssuedInformation where
  manifest : String
  inputs : List String
  deriving DecidableEq

structure Prepared where
  scope : Scope
  chart : Chart
  comparison : Comparison chart
  model : String
  beforePins : SurveyPins
  afterPins : SurveyPins
  issuedInformation : Option IssuedInformation

structure ForecastRow where
  oldOutlet : String
  newOutlet : String
  issue : ℚ
  horizon : ℚ
  deriving DecidableEq

structure SurveyRow where
  originals : SurveyPins
  acquired : Window
  available : ℚ
  definite : List String
  possible : List String
  assessment : Assessment
  deriving DecidableEq

structure Report where
  scope : Scope
  source : String
  model : String
  forecast : ForecastRow
  before : SurveyRow
  after : SurveyRow
  issuedInformation : Option IssuedInformation
  result : Result
  bracket : Option Window
  deriving DecidableEq

def require (condition : Prop) [Decidable condition] : Option Unit :=
  if condition then some () else none

private theorem require_sound {condition : Prop} [Decidable condition] {witness : Unit}
    (accepted : require condition = some witness) : condition := by
  unfold require at accepted
  split at accepted
  · assumption
  · contradiction

def label? : Value → Option String
  | .string name => do
    let first ← name.toList.head?
    let last ← name.toList.getLast?
    require (name.length ≤ 128 ∧ first.isWhitespace = false ∧ last.isWhitespace = false)
    return name
  | _ => none

def digest? : Value → Option String
  | .string digest => if Graph.digestSyntax digest then some digest else none
  | _ => none

def exact (fields : List (String × Value)) (name value : String) : Option Unit :=
  field? fields name >>= literal? value

private def window? (bits : Nat) : Value → Option Window
  | .array [first, last] => do
    let lower ← rational? bits first
    let upper ← rational? bits last
    if ordered : lower ≤ upper then some ⟨lower, upper, ordered⟩ else none
  | _ => none

def scopeKeys := ["reach_id", "horizontal_datum", "vertical_datum", "time_epoch"]

def scope? (fields : List (String × Value)) : Option Scope := do
  return ⟨← field? fields "reach_id" >>= label?, ← field? fields "horizontal_datum" >>= label?,
    ← field? fields "vertical_datum" >>= label?, ← field? fields "time_epoch" >>= label?⟩

private def edge? (value : Value) : Option MappedEdge := do
  let fields ← object? ["id", "upstream", "downstream"] value
  let id ← field? fields "id" >>= label?
  let upstream ← field? fields "upstream" >>= label?
  let downstream ← field? fields "downstream" >>= label?
  return ⟨id, upstream, downstream⟩

private def chart? (value : Value) : Option RegisteredChart := do
  let fields ← object? (["format", "nodes", "outlet_nodes", "edges"] ++ scopeKeys) value
  exact fields "format" "scicert-river-r03-network-chart/1"
  let scope ← scope? fields
  let vertices ← field? fields "nodes" >>= array? label?
  let outlets ← field? fields "outlet_nodes" >>= array? label?
  let edges ← field? fields "edges" >>= array? edge?
  require (3 ≤ vertices.length ∧ 2 ≤ outlets.length ∧ edges ≠ [])
  if valid : vertices.Nodup ∧ outlets.Nodup ∧ (edges.map MappedEdge.id).Nodup ∧
      (∀ outlet ∈ outlets, outlet ∈ vertices) ∧
      (∀ edge ∈ edges, edge.arrow.origin ∈ vertices ∧ edge.arrow.destination ∈ vertices ∧
        edge.arrow.origin ∉ outlets ∧ edge.arrow.origin ≠ edge.arrow.destination) then
    return ⟨scope, ⟨vertices, outlets, edges, valid.1, valid.2.1, valid.2.2.1, valid.2.2.2.1, valid.2.2.2.2⟩⟩
  else none

private def roleKeys := ["chart_sha256", "forecast_sha256", "before_sha256", "after_sha256"]

private def pinned (documents : Documents) (fields : List (String × Value)) : Option Unit := do
  exact fields "chart_sha256" documents.chart.measuredDigest
  exact fields "forecast_sha256" documents.forecast.measuredDigest
  exact fields "before_sha256" documents.before.measuredDigest
  exact fields "after_sha256" documents.after.measuredDigest

private def request? (documents : Documents) (value : Value) : Option Bool := do
  let fields ← object? ("format" :: roleKeys) value
  pinned documents fields
  match ← field? fields "format" with
  | .string "scicert-river-r03-route-comparison-request/1" => return false
  | .string "scicert-river-r03-route-comparison-request/2" => return true
  | _ => none

private def readForecast (bits : Nat) (fields : List (String × Value)) : Option ForecastRow := do
  return ⟨← field? fields "old_outlet" >>= label?, ← field? fields "new_outlet" >>= label?,
    ← field? fields "issued_at_s" >>= rational? bits, ← field? fields "valid_through_s" >>= rational? bits⟩

private def forecast? (bits : Nat) (documents : Documents) (chart : Chart) (dated : Bool) (value : Value) :
    Option (PinnedForecast chart) := do
  let extra := if dated then ["information_sha256"] else []
  let fields ← object? (["format", "chart_sha256", "baseline_sha256", "model_sha256", "source_node",
    "old_outlet", "new_outlet", "issued_at_s", "valid_through_s"] ++ extra) value
  exact fields "format" (if dated then "scicert-river-r03-route-forecast/2" else "scicert-river-r03-route-forecast/1")
  exact fields "chart_sha256" documents.chart.measuredDigest
  exact fields "baseline_sha256" documents.before.measuredDigest
  let source ← field? fields "source_node" >>= label?
  let model ← field? fields "model_sha256" >>= digest?
  let forecast ← readForecast bits fields
  let issue ← if dated then (field? fields "information_sha256" >>= digest?).map some else some none
  if selected : source ∈ chart.vertices ∧ source ∉ chart.outlets ∧ forecast.oldOutlet ∈ chart.outlets ∧
      forecast.newOutlet ∈ chart.outlets ∧ forecast.oldOutlet ≠ forecast.newOutlet ∧ forecast.issue < forecast.horizon then
    return ⟨⟨source, forecast.oldOutlet, forecast.newOutlet, forecast.issue, forecast.horizon,
      selected.1, selected.2.1, selected.2.2.1, selected.2.2.2.1, selected.2.2.2.2.1, selected.2.2.2.2.2⟩, model, issue⟩
  else none

private def edgeState? (value : Value) : Option (String × EdgeState) := do
  let fields ← object? ["id", "state"] value
  let id ← field? fields "id" >>= label?
  match ← field? fields "state" with
  | .string "PRESENT" => return (id, .present)
  | .string "ABSENT" => return (id, .absent)
  | .string "UNRESOLVED" => return (id, .unresolved)
  | _ => none

private def readingPins? (fields : List (String × Value)) : Option SurveyPins := do
  return ⟨← field? fields "survey_sha256" >>= digest?, ← field? fields "survey_to_chart_sha256" >>= digest?⟩

private def observation? (bits : Nat) (chartPin : String) (chart : Chart) (value : Value) : Option (PinnedObservation chart) := do
  let fields ← object? ["format", "chart_sha256", "survey_sha256", "survey_to_chart_sha256",
    "acquired_s", "available_s", "edge_states"] value
  exact fields "format" "scicert-river-r03-connectivity-snapshot/1"
  exact fields "chart_sha256" chartPin
  let pins ← readingPins? fields
  let acquired ← field? fields "acquired_s" >>= window? bits
  let available ← field? fields "available_s" >>= rational? bits
  let marks ← field? fields "edge_states" >>= array? edgeState?
  let snapshot ← Snapshot.check chart marks
  if ordered : acquired.last ≤ available then some ⟨pins, ⟨snapshot, acquired, available, ordered⟩⟩ else none

private def availability? (bits : Nat) (value : Value) : Option (String × ℚ) := do
  let fields ← object? ["sha256", "available_s"] value
  return ⟨← field? fields "sha256" >>= digest?, ← field? fields "available_s" >>= rational? bits⟩

private def issueManifest? (bits : Nat) (issue : ℚ) (model : String) (restricted : List String) (value : Value) :
    Option (List (String × ℚ)) :=
  (object? ["format", "issued_at_s", "inputs"] value).bind fun fields =>
  (exact fields "format" "scicert-river-r03-route-as-of/1").bind fun _ =>
  (field? fields "issued_at_s" >>= rational? bits).bind fun issued =>
  (field? fields "inputs" >>= array? (availability? bits)).bind fun inputs =>
  let keys := inputs.map Prod.fst
  (require (issued = issue ∧ keys ≠ [] ∧ keys.length ≤ 64 ∧ keys.Nodup ∧ model ∈ keys)).bind fun _ =>
  (require (inputs.all (fun row => decide (row.1 ∉ restricted ∧ row.2 ≤ issue)) = true)).bind fun _ =>
  some inputs

private theorem issueManifest_sound {bits : Nat} {issue : ℚ} {model : String} {restricted : List String}
    {value : Value} {rows : List (String × ℚ)} (decoded : issueManifest? bits issue model restricted value = some rows) :
    model ∈ rows.map Prod.fst ∧ (∀ row ∈ rows, row.1 ∉ restricted ∧ row.2 ≤ issue) := by
  simp only [issueManifest?, Option.bind_eq_some_iff] at decoded
  obtain ⟨_, _, _, _, _, _, _, _, _, registered, _, timing, same⟩ := decoded
  cases same
  exact ⟨(require_sound registered).2.2.2.2,
    fun row member => of_decide_eq_true (List.all_eq_true.mp (require_sound timing) row member)⟩

private def present (documents : Documents) (pins : List String) : Option Unit :=
  require (pins.all (fun pin => (documents.original? pin).isSome) = true)

def withheldOriginals (documents : Documents) (before after : SurveyPins) : List String :=
  [documents.after.measuredDigest, after.survey] ++
    if after.registration = before.registration then [] else [after.registration]

def restrictedIssueInputs (documents : Documents) (before after : SurveyPins) (manifest : String) : List String :=
  manifest :: documents.request.measuredDigest :: documents.forecast.measuredDigest :: withheldOriginals documents before after

private def issueRoots (documents : Documents) (before : SurveyPins) (model : String) : List String :=
  [documents.chart.measuredDigest, documents.before.measuredDigest, before.survey, before.registration, model]

private def readIssue (documents : Documents) (bits : Nat) (wire : Wire.Limits) (issue : ℚ) (model : String)
    (before after : SurveyPins) (pin : String) : Option IssuedInformation :=
  let restricted := restrictedIssueInputs documents before after pin
  (require (pin ∉ restricted.tail ∧ pin ∉ issueRoots documents before model)).bind fun _ =>
  (documents.original? pin).bind fun manifest =>
  (decodeBytes (issueManifest? bits issue model restricted) manifest.bytes wire).bind fun rows =>
  let inputs := (rows.map Prod.fst).insertionSort (· ≤ ·)
  (present documents inputs).bind fun _ => some ⟨pin, inputs⟩

private def provenance? (documents : Documents) (bits : Nat) (wire : Wire.Limits) {chart : Chart}
    (forecast : PinnedForecast chart) (before after : SurveyPins) : Option (Option IssuedInformation) :=
  let withheld := withheldOriginals documents before after
  (require ((issueRoots documents before forecast.model).all (fun root => decide (root ∉ withheld)) = true)).bind fun _ =>
  (match forecast.information with
    | none => (present documents [forecast.model]).map (fun _ => none)
    | some pin => (readIssue documents bits wire forecast.forecast.issued forecast.model before after pin).map some).bind
    fun information =>
  (present documents [before.survey, before.registration, after.survey, after.registration]).bind fun _ => some information

private theorem provenance_issued {documents : Documents} {bits : Nat} {wire : Wire.Limits} {chart : Chart}
    {forecast : PinnedForecast chart} {before after : SurveyPins} {information : IssuedInformation}
    (accepted : provenance? documents bits wire forecast before after = some (some information)) :
    ∃ manifest rows,
      documents.original? information.manifest = some manifest ∧
      (∃ value, Grammar.ByteDocument manifest.bytes value ∧ Grammar.Admissible wire manifest.bytes value ∧
        issueManifest? bits forecast.forecast.issued forecast.model
          (restrictedIssueInputs documents before after information.manifest) value = some rows) ∧
      information.inputs = (rows.map Prod.fst).insertionSort (· ≤ ·) ∧ forecast.model ∈ information.inputs ∧
      (∀ row ∈ rows, row.1 ∉ restrictedIssueInputs documents before after information.manifest ∧
        row.2 ≤ forecast.forecast.issued ∧ (documents.original? row.1).isSome = true) := by
  simp only [provenance?, Option.bind_eq_some_iff] at accepted
  obtain ⟨_, _, issued, checkedIssue, _, _, same⟩ := accepted
  have issuedExact := Option.some.inj same
  subst issued
  cases chosen : forecast.information with
  | none => simp [chosen, Option.map_eq_some_iff] at checkedIssue
  | some pin =>
    simp only [chosen, Option.map_eq_some_iff, Option.some.injEq, exists_eq_right] at checkedIssue
    simp only [readIssue, Option.bind_eq_some_iff] at checkedIssue
    obtain ⟨_, _, manifest, original, rows, decoding, _, presentRows, equal⟩ := checkedIssue
    have exactInfo := Option.some.inj equal
    subst information
    obtain ⟨value, raw, admissible, decoded⟩ := decodeBytes_sound decoding
    obtain ⟨registered, timed⟩ := issueManifest_sound decoded
    refine ⟨manifest, rows, original, ⟨value, raw, admissible, decoded⟩, rfl,
      (List.mem_insertionSort _).mpr registered, ?_⟩
    intro row member
    have listed : row.1 ∈ (rows.map Prod.fst).insertionSort (· ≤ ·) :=
      (List.mem_insertionSort _).mpr (List.mem_map.mpr ⟨row, member, rfl⟩)
    exact ⟨(timed row member).1, (timed row member).2, List.all_eq_true.mp (require_sound presentRows) row.1 listed⟩

structure BaselineContext where
  scope : Scope
  before : SurveyPins
  availability : ℚ
  issue : ℚ
  dated : Bool

/-- Apply a fit-only gate before decoding the protected follow-up snapshot. -/
def reopenWith {α β : Type} (documents : Documents) (limits : Limits)
    (beforeFollowup : BaselineContext → Option α) (emit : Prepared → α → β) : Option β :=
  (require (documents.all.all (fun original => !original.bytes.isEmpty) = true ∧
    (documents.all.map (·.bytes.length)).sum ≤ limits.wire.bytes)).bind fun _ =>
  (decodeBytes (request? documents) documents.request.bytes limits.wire).bind fun dated =>
  (decodeBytes chart? documents.chart.bytes limits.wire).bind fun registered =>
  (decodeBytes (forecast? limits.timeBits documents registered.chart dated) documents.forecast.bytes limits.wire).bind fun forecast =>
  let readObservation := observation? limits.timeBits documents.chart.measuredDigest registered.chart
  (decodeBytes readObservation documents.before.bytes limits.wire).bind fun before =>
  (beforeFollowup ⟨registered.scope, before.original, before.observed.available, forecast.forecast.issued, dated⟩).bind fun gate =>
  (decodeBytes readObservation documents.after.bytes limits.wire).bind fun after =>
  (Comparison.check forecast.forecast before.observed after.observed).bind fun comparison =>
  (provenance? documents limits.timeBits limits.wire forecast before.original after.original).bind fun information =>
  some (emit ⟨registered.scope, registered.chart, comparison, forecast.model, before.original, after.original, information⟩ gate)

def reopen (documents : Documents) (limits : Limits) : Option Prepared :=
  reopenWith documents limits (fun _ => some ()) (fun prepared _ => prepared)

theorem reopenWith_gate {α : Type} {documents : Documents} {limits : Limits}
    {gate : BaselineContext → Option α} {prepared : Prepared} {witness : α}
    (accepted : reopenWith documents limits gate Prod.mk = some (prepared, witness)) :
    ∃ context, gate context = some witness := by
  simp only [reopenWith, Option.bind_eq_some_iff] at accepted
  obtain ⟨_, _, dated, _, chart, _, forecast, _, before, _, checked, exactGate,
    _, _, _, _, _, _, equal⟩ := accepted
  have same : checked = witness := congrArg Prod.snd (Option.some.inj equal)
  rw [same] at exactGate
  exact ⟨⟨chart.scope, before.original, before.observed.available, forecast.forecast.issued, dated⟩, exactGate⟩

private def surveyRow {chart : Chart} (pins : SurveyPins) (observation : Observation chart) (source expected : String) : SurveyRow :=
  ⟨pins, observation.acquired, observation.available, observation.snapshot.definiteOutlets source,
    observation.snapshot.possibleOutlets source, observation.snapshot.assessment source expected⟩

def Prepared.result (prepared : Prepared) : Report :=
  let compared := prepared.comparison
  let forecast := compared.forecast
  ⟨prepared.scope, forecast.origin, prepared.model,
    ⟨forecast.oldOutlet, forecast.newOutlet, forecast.issued, forecast.horizon⟩,
    surveyRow prepared.beforePins compared.before forecast.origin forecast.oldOutlet,
    surveyRow prepared.afterPins compared.after forecast.origin forecast.newOutlet,
    prepared.issuedInformation, compared.result, compared.bracket⟩

private def assessment? : Value → Option Assessment
  | .string "ESTABLISHED" => some .established
  | .string "CONTRADICTED" => some .contradicted
  | .string "UNRESOLVED" => some .unresolved
  | _ => none

private def result? : Value → Option Result
  | .string "SUPPORTED" => some .supported
  | .string "CONTRADICTED" => some .contradicted
  | .string "UNRESOLVED" => some .unresolved
  | _ => none

private def surveyRow? (bits : Nat) (value : Value) : Option SurveyRow := do
  let fields ← object? ["survey_sha256", "survey_to_chart_sha256", "acquired_s", "available_s",
    "definite_outlets", "possible_outlets", "expected_exclusive_outlet"] value
  return ⟨← readingPins? fields, ← field? fields "acquired_s" >>= window? bits,
    ← field? fields "available_s" >>= rational? bits, ← field? fields "definite_outlets" >>= array? label?,
    ← field? fields "possible_outlets" >>= array? label?, ← field? fields "expected_exclusive_outlet" >>= assessment?⟩

private def issueRow? (value : Value) : Option IssuedInformation := do
  let fields ← object? ["manifest_sha256", "input_sha256s"] value
  return ⟨← field? fields "manifest_sha256" >>= digest?, ← field? fields "input_sha256s" >>= array? digest?⟩

private def bracket? (bits : Nat) : Value → Option (Option Window)
  | .null => some none
  | value => (window? bits value).map some

def readReport? (documents : Documents) (prepared : Prepared) (bits : Nat) (calibrated : Bool) (value : Value) :
    Option (Report × Option Value) := do
  let closed := ["survey_origin_authenticated", "forecast_issue_authenticated", "exner_balance_established", "field_qualification_established"]
  let extra := if prepared.issuedInformation.isSome then ["issued_information"] else []
  let calibration := if calibrated then ["survey_registration_covariance"] else []
  let fields ← object? (["format", "status", "request_sha256", "originals", "scope", "model_sha256", "source_node",
    "forecast", "before", "after", "comparison", "net_switch_observation_bracket_s"] ++ extra ++ calibration ++ closed) value
  exact fields "format" (if calibrated then "scicert-river-r03-route-comparison/2" else "scicert-river-r03-route-comparison/1")
  exact fields "status" "CONDITIONAL_TOPOLOGY_COMPARISON"
  exact fields "request_sha256" documents.request.measuredDigest
  let pins ← field? fields "originals" >>= object? roleKeys
  pinned documents pins
  require (closed.all (fun name => field? fields name == some (.bool false)) = true)
  let scope ← field? fields "scope" >>= object? scopeKeys >>= scope?
  let source ← field? fields "source_node" >>= label?
  let model ← field? fields "model_sha256" >>= digest?
  let forecast ← field? fields "forecast" >>= object? ["old_outlet", "new_outlet", "issued_at_s", "valid_through_s"] >>= readForecast bits
  let before ← field? fields "before" >>= surveyRow? bits
  let after ← field? fields "after" >>= surveyRow? bits
  let issued ← if prepared.issuedInformation.isSome then (field? fields "issued_information" >>= issueRow?).map some else some none
  let result ← field? fields "comparison" >>= result?
  let bracket ← field? fields "net_switch_observation_bracket_s" >>= bracket? bits
  return (⟨scope, source, model, forecast, before, after, issued, result, bracket⟩, field? fields "survey_registration_covariance")

private def report? (documents : Documents) (prepared : Prepared) (bits : Nat) (value : Value) : Option Report :=
  (readReport? documents prepared bits false value).map Prod.fst

structure Checked (selected : List String) (documents : Documents) (limits : Limits) where
  prepared : Prepared
  report : Report
  originalsExact : documents.pins = selected
  inputsExact : reopen documents limits = some prepared
  reportExact : decodeBytes (report? documents prepared limits.timeBits) documents.report.bytes limits.wire = some report
  calculationExact : prepared.result = report

inductive Failure where
  | originalMismatch | inputsRejected | reportRejected | calculationMismatch
  deriving DecidableEq, Repr

def check (selected : List String) (documents : Documents) (limits : Limits) :
    Except Failure (Checked selected documents limits) :=
  if originals : documents.pins = selected then
    if selected.Nodup ∧ selected.all Graph.digestSyntax = true then
      match inputExact : reopen documents limits with
      | none => .error .inputsRejected
      | some prepared =>
        match reportExact : decodeBytes (report? documents prepared limits.timeBits) documents.report.bytes limits.wire with
        | none => .error .reportRejected
        | some report =>
          if calculationExact : prepared.result = report then
            .ok ⟨prepared, report, originals, inputExact, reportExact, calculationExact⟩
          else .error .calculationMismatch
    else .error .originalMismatch
  else .error .originalMismatch

theorem Checked.reportByteMeaning {selected documents limits} (checked : Checked selected documents limits) :
    ∃ value, Grammar.ByteDocument documents.report.bytes value ∧ Grammar.Admissible limits.wire documents.report.bytes value ∧
      report? documents checked.prepared limits.timeBits value = some checked.report :=
  decodeBytes_sound checked.reportExact

theorem Checked.inputByteMeaning {selected documents limits} (checked : Checked selected documents limits) :
    ∀ original ∈ documents.inputs,
      ∃ value, Grammar.ByteDocument original.bytes value ∧ Grammar.Admissible limits.wire original.bytes value := by
  have accepted := checked.inputsExact
  simp only [reopen, reopenWith, Option.bind_some, Option.bind_eq_some_iff] at accepted
  obtain ⟨_, _, dated, requestExact, registered, chartExact, forecast, forecastExact, before, beforeExact,
    after, afterExact, _, _, _, _, _⟩ := accepted
  obtain ⟨requestValue, requestBytes, requestLimits, _⟩ := decodeBytes_sound requestExact
  obtain ⟨chartValue, chartBytes, chartLimits, _⟩ := decodeBytes_sound chartExact
  obtain ⟨forecastValue, forecastBytes, forecastLimits, _⟩ := decodeBytes_sound forecastExact
  obtain ⟨beforeValue, beforeBytes, beforeLimits, _⟩ := decodeBytes_sound beforeExact
  obtain ⟨afterValue, afterBytes, afterLimits, _⟩ := decodeBytes_sound afterExact
  intro original member
  simp only [Documents.inputs, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact ⟨requestValue, requestBytes, requestLimits⟩
  · exact ⟨chartValue, chartBytes, chartLimits⟩
  · exact ⟨forecastValue, forecastBytes, forecastLimits⟩
  · exact ⟨beforeValue, beforeBytes, beforeLimits⟩
  · exact ⟨afterValue, afterBytes, afterLimits⟩

/-- Each reported forecast input comes from the selected original as-of manifest and precedes or meets issue time. -/
theorem Checked.reportedIssueSound {selected documents limits} (checked : Checked selected documents limits)
    {information : IssuedInformation} (reported : checked.report.issuedInformation = some information) :
    ∃ manifest rows,
      documents.original? information.manifest = some manifest ∧
      (∃ value, Grammar.ByteDocument manifest.bytes value ∧ Grammar.Admissible limits.wire manifest.bytes value ∧
        issueManifest? limits.timeBits checked.report.forecast.issue checked.report.model
          (restrictedIssueInputs documents checked.report.before.originals checked.report.after.originals information.manifest)
          value = some rows) ∧
      information.inputs = (rows.map Prod.fst).insertionSort (· ≤ ·) ∧ checked.report.model ∈ information.inputs ∧
      (∀ row ∈ rows,
        row.1 ∉ restrictedIssueInputs documents checked.report.before.originals checked.report.after.originals information.manifest ∧
        row.2 ≤ checked.report.forecast.issue ∧ (documents.original? row.1).isSome = true) := by
  have accepted := checked.inputsExact
  simp only [reopen, reopenWith, Option.bind_some, Option.bind_eq_some_iff] at accepted
  obtain ⟨_, _, _, _, _, _, forecast, _, before, _, after, _, compared, clockExact, issue, presence, equal⟩ := accepted
  have preparedExact := Option.some.inj equal
  have timeExact : compared.forecast.issued = forecast.forecast.issued := by
    unfold Comparison.check at clockExact
    split at clockExact
    · cases Option.some.inj clockExact
      rfl
    · contradiction
  rw [← checked.calculationExact, ← preparedExact] at reported ⊢
  change issue = some information at reported
  rw [reported] at presence
  simpa only [Prepared.result, surveyRow, timeExact] using provenance_issued presence

theorem Checked.reportedOutletBounds {selected documents limits} (checked : Checked selected documents limits) (outlet : String) :
    let compared := checked.prepared.comparison
    let source := compared.forecast.origin
    ((outlet ∈ checked.report.before.definite ↔ ∀ edges, compared.before.snapshot.Compatible edges →
        compared.before.snapshot.reachableOutlet edges source outlet) ∧
      (outlet ∈ checked.report.before.possible ↔ ∃ edges, compared.before.snapshot.Compatible edges ∧
        compared.before.snapshot.reachableOutlet edges source outlet)) ∧
    ((outlet ∈ checked.report.after.definite ↔ ∀ edges, compared.after.snapshot.Compatible edges →
        compared.after.snapshot.reachableOutlet edges source outlet) ∧
      (outlet ∈ checked.report.after.possible ↔ ∃ edges, compared.after.snapshot.Compatible edges ∧
        compared.after.snapshot.reachableOutlet edges source outlet)) := by
  rw [← checked.calculationExact]
  exact ⟨checked.prepared.comparison.before.snapshot.outletBounds_exact _ outlet,
    checked.prepared.comparison.after.snapshot.outletBounds_exact _ outlet⟩

theorem Checked.reportedOutcomeSound {selected documents limits} (checked : Checked selected documents limits)
    (beforeEdges afterEdges : String → Bool)
    (before : checked.prepared.comparison.before.snapshot.Compatible beforeEdges)
    (after : checked.prepared.comparison.after.snapshot.Compatible afterEdges) :
    let compared := checked.prepared.comparison
    let baseline := compared.before.snapshot.Exclusive beforeEdges checked.report.source checked.report.forecast.oldOutlet
    let followup := compared.after.snapshot.Exclusive afterEdges checked.report.source checked.report.forecast.newOutlet
    match checked.report.result with
    | .supported => baseline ∧ followup ∧ checked.report.forecast.oldOutlet ≠ checked.report.forecast.newOutlet
    | .contradicted => ¬ (baseline ∧ followup)
    | .unresolved => checked.report.bracket = none := by
  rw [← checked.calculationExact]
  let compared := checked.prepared.comparison
  change match compared.result with
    | .supported => _ ∧ _ ∧ _
    | .contradicted => ¬ (_ ∧ _)
    | .unresolved => compared.bracket = none
  cases outcome : compared.result with
  | supported => exact compared.supported_sound before after outcome
  | contradicted => exact compared.contradicted_sound before after outcome
  | unresolved => simp [Comparison.bracket, outcome]

theorem Checked.reportedBracketSound {selected documents limits} (checked : Checked selected documents limits)
    {beforeTime afterTime : ℝ} (supported : checked.report.result = .supported)
    (before : checked.report.before.acquired.Contains beforeTime) (after : checked.report.after.acquired.Contains afterTime) :
    ∃ bracket, checked.report.bracket = some bracket ∧ beforeTime ≤ afterTime ∧
      ∀ instant, beforeTime ≤ instant → instant ≤ afterTime → bracket.Contains instant := by
  rw [← checked.calculationExact] at supported before after ⊢
  exact ⟨checked.prepared.comparison.outerWindow, checked.prepared.comparison.bracket_sound supported before after⟩

end GeoLean.RiverFormation.R03.RouteOriginals

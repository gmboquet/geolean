import GeoLean.Proof.OneStrataRegisteredChart

/-! Original-backed infeasibility for both R03 variants that use the adopted
prior windows. The measured hashes and the approval of those inputs belong
to the verifier. This slice does not certify the feasible projection,
observations, or the statistical implications of the prior. -/
namespace GeoLean.OneStrata.R03.PriorContradiction

open GeoLean.Wire
open GeoLean.Proof.ControlledStudyOriginals (Hasher Pinned)
open GeoLean.Proof.OneStrataUseSource (CheckedSection Interval Position Request Trajectory)
open GeoLean.Proof.OneStrataRegisteredChart (Chart chart? pin? literalAt)

private def regime := "raw_monotone_and_prior_constrained_outputs"
private def solver := "EXACT_WEIGHTED_LEAST_SQUARES_MONOTONE_CALENDAR_AGE"
private def timeAxis := "calendar-year-BP1950"
private def depthAxis := "metre-positive-down"
private def sectionBytes := 4 * 1024 * 1024

def ablationLimits : Limits := ⟨12 * 1024 * 1024, 24, 480000, 8192⟩

def priorLimits : Limits := { ablationLimits with bytes := sectionBytes }

private def positionKey? (key : String) : Option Nat := do
  let index ← key.toNat?
  guard (0 < index ∧ index ≤ 4096 ∧ toString index = key)
  return index

def roster? (entry? : Value → Option α) : Value → Option (List (Nat × α))
  | .object fields => fields.mapM fun (key, value) => do
    return (← positionKey? key, ← entry? value)
  | _ => none

structure AblationRequest where
  sectionRequest : String
  prior : String
  chart : Chart
  weights : List (Nat × ℚ)

private def positiveWeight? (value : Value) : Option ℚ := do
  let weight ← Fields.rational? 128 value
  guard (0 < weight)
  return weight

def request? (value : Value) : Option AblationRequest := do
  let fields ← Fields.object? ["format", "case_id", "regime_cell", "section_request_sha256",
    "prior_sha256", "time_registration", "depth_registration", "position_weights", "solver"] value
  literalAt fields "format" "scicert-onestrata-r03-ablation-request/1"
  literalAt fields "case_id" "ONESTRATA"
  literalAt fields "regime_cell" regime
  literalAt fields "solver" solver
  return ⟨← fields.lookup "section_request_sha256" >>= pin?, ← fields.lookup "prior_sha256" >>= pin?,
    ← chart? (← fields.lookup "time_registration") (← fields.lookup "depth_registration"),
    ← fields.lookup "position_weights" >>= roster? positiveWeight?⟩

private def ageWindow? (bits : Nat) : Value → Option Interval
  | .array [first, second] => do
    let lower ← Fields.rational? bits first
    let upper ← Fields.rational? bits second
    guard (lower ≤ upper)
    return ⟨lower, upper⟩
  | _ => none

def prior? (profile : String) (chart : Chart) (value : Value) : Option (List (Nat × Interval)) := do
  let fields ← Fields.object? ["format", "profile_id", "section", "time_axis", "depth_axis",
    "target_datum", "windows_bp_years"] value
  literalAt fields "format" "scicert-onestrata-r03-depth-prior/1"
  literalAt fields "profile_id" profile
  literalAt fields "section" chart.sectionName
  literalAt fields "time_axis" timeAxis
  literalAt fields "depth_axis" depthAxis
  literalAt fields "target_datum" chart.targetDatum
  let windows ← fields.lookup "windows_bp_years" >>= roster? (ageWindow? 128)
  guard (!windows.isEmpty)
  return windows

structure Witness where
  lowerPosition : Nat
  upperPosition : Nat
  required : ℚ
  available : ℚ
  deriving DecidableEq, Repr

private def contradiction? (value : Value) : Option Witness := do
  let fields ← Fields.object? ["status", "contradiction", "ages_bp_years", "blocks",
    "weighted_squared_loss_bp_years2", "optimality_certificate"] value
  literalAt fields "status" "INFEASIBLE"
  let .null ← fields.lookup "ages_bp_years" | none
  let .array [] ← fields.lookup "blocks" | none
  let .null ← fields.lookup "weighted_squared_loss_bp_years2" | none
  let .null ← fields.lookup "optimality_certificate" | none
  let witness ← fields.lookup "contradiction" >>= Fields.object? ["lower_position", "upper_position",
    "required_minimum_bp_years", "available_maximum_bp_years"]
  return ⟨← witness.lookup "lower_position" >>= Fields.natural? 4096,
    ← witness.lookup "upper_position" >>= Fields.natural? 4096,
    ← witness.lookup "required_minimum_bp_years" >>= Fields.rational? 8192,
    ← witness.lookup "available_maximum_bp_years" >>= Fields.rational? 8192⟩

abbrev EnvelopeFields := List (String × Value) × List (String × Value)

def ablationFields? (requestPin priorPin sectionRequestPin : String) (producer : Request)
    (chart : Chart) (domain : Interval) (value : Value) : Option EnvelopeFields := do
  let fields ← Fields.object? ["format", "status", "case_id", "regime_cell", "task_id",
    "request_sha256", "prior_sha256", "section", "time_axis", "depth_axis", "depth_datum", "solver",
    "model_domain_bp_years", "ordered_positions", "positions", "ablation", "prior_only_target",
    "producer_interval_coverage_established", "empirical_accuracy_established",
    "field_qualification_established", "kernel_checked", "result_sha256"] value
  literalAt fields "format" "scicert-onestrata-r03-age-ablation/1"
  literalAt fields "status" "CONDITIONAL_ABLATIONS_RECONSTRUCTED"
  literalAt fields "case_id" "ONESTRATA"
  literalAt fields "regime_cell" regime
  literalAt fields "task_id" "PILOT-ONESTRATA-R03-AGE-ABLATIONS"
  literalAt fields "request_sha256" requestPin
  literalAt fields "prior_sha256" priorPin
  literalAt fields "time_axis" timeAxis
  literalAt fields "depth_axis" depthAxis
  literalAt fields "depth_datum" chart.targetDatum
  literalAt fields "solver" solver
  literalAt fields "prior_only_target" "MIDPOINT_OF_ADMISSIBLE_WINDOW_OR_MODEL_DOMAIN"
  let _ ← fields.lookup "result_sha256" >>= pin?
  guard ((fields.lookup "model_domain_bp_years" >>= ageWindow? 8192) = some domain)
  let .object sectionFields ← fields.lookup "section" | none
  literalAt sectionFields "profile_id" producer.profile
  literalAt sectionFields "release_id" producer.release
  literalAt sectionFields "time_axis" producer.timeAxis
  literalAt sectionFields "request_sha256" sectionRequestPin
  literalAt sectionFields "section_sha256" producer.sectionDigest
  literalAt sectionFields "metadata_sha256" producer.metadataDigest
  literalAt sectionFields "status" "TRAJECTORY_CHECKS_PASSED"
  guard (["producer_interval_coverage_established", "empirical_accuracy_established",
    "field_qualification_established", "kernel_checked"].all fun name => match fields.lookup name with
      | some (.bool false) => true
      | _ => false)
  let ablation ← fields.lookup "ablation" >>= Fields.object?
    ["independent_monotone", "prior_constrained", "prior_only"]
  return (fields, ablation)

def witness? : EnvelopeFields → Option Witness := fun (_, ablation) => do
  let constrained ← ablation.lookup "prior_constrained" >>= contradiction?
  guard ((ablation.lookup "prior_only" >>= contradiction?) = some constrained)
  return constrained

/-- Read the matching witnesses from the two reported infeasible variants. -/
def report? (requestPin priorPin sectionRequestPin : String) (producer : Request) (chart : Chart) (domain : Interval)
    (value : Value) : Option Witness :=
  ablationFields? requestPin priorPin sectionRequestPin producer chart domain value >>= witness?

structure Point where
  position : Nat
  depth : ℚ
  band : Interval
  deriving DecidableEq

def calendarDomain (chart : Chart) (domain : Interval) : Interval :=
  ⟨chart.calendarAge domain.lower, chart.calendarAge domain.upper⟩

def effective (chart : Chart) (domain : Interval) (windows : List (Nat × Interval))
    (position : Position) : Point :=
  let band := (windows.lookup position.index).getD domain
  ⟨position.index, chart.depthAt position.height,
    ⟨max domain.lower band.lower, min domain.upper band.upper⟩⟩

def positionWindows (chart : Chart) (domain : Interval) (windows : List (Nat × Interval))
    (positions : List Position) : List Point :=
  positions.map (effective chart (calendarDomain chart domain) windows)

def BoundsHold (points : List Point) (age : Nat → ℚ) : Prop :=
  ∀ point ∈ points, point.band.lower ≤ age point.position ∧ age point.position ≤ point.band.upper

/-- Distinct depths are monotone, and coincident positions have one age. -/
def Ordered (points : List Point) (age : Nat → ℚ) : Prop :=
  ∀ first ∈ points, ∀ second ∈ points, first.depth ≤ second.depth → age first.position ≤ age second.position

structure Originals where
  request : List UInt8
  prior : List UInt8
  report : List UInt8
  requestPin : String
  reportPin : String

structure CheckedInputs {hash selected request sectionRaw service limits}
    (producer : CheckedSection hash selected request sectionRaw service limits) (original : Originals) where
  ablation : AblationRequest
  windows : List (Nat × Interval)
  requestPin : Pinned hash original.request original.requestPin
  priorPin : Pinned hash original.prior ablation.prior
  reportPin : Pinned hash original.report original.reportPin
  requestRead : Fields.decodeBytes request? original.request ablationLimits = some ablation
  priorRead : Fields.decodeBytes (prior? producer.observed.profile ablation.chart) original.prior priorLimits = some windows
  sectionSelection : ablation.sectionRequest = selected
  trajectory : Trajectory
  trajectoryRead : producer.trajectory = some trajectory
  trajectoryPasses : trajectory.passes = true

def CheckedInputs.envelope? {hash selected request sectionRaw service limits}
    {producer : CheckedSection hash selected request sectionRaw service limits} {original : Originals}
    (inputs : CheckedInputs producer original) : Value → Option EnvelopeFields :=
  ablationFields? original.requestPin inputs.ablation.prior selected producer.target inputs.ablation.chart
    (calendarDomain inputs.ablation.chart producer.producer.domain)

structure CheckedEnvelope {hash selected request sectionRaw service limits}
    {producer : CheckedSection hash selected request sectionRaw service limits} {original : Originals}
    (inputs : CheckedInputs producer original) where
  value : Value
  fields : EnvelopeFields
  parsed : parseBytes original.report ablationLimits = .ok value
  bound : inputs.envelope? value = some fields

def CheckedInputs.readEnvelope {hash selected request sectionRaw service limits}
    {producer : CheckedSection hash selected request sectionRaw service limits} {original : Originals}
    (inputs : CheckedInputs producer original) : Option (CheckedEnvelope inputs) :=
  match parsed : parseBytes original.report ablationLimits with
  | .error _ => none
  | .ok value => do
    let ⟨fields, bound⟩ ← (inputs.envelope? value).attach
    return ⟨value, fields, parsed, bound⟩

/-- Project a typed check from the one parsed envelope, retaining its original
byte decoding claim without re-parsing the report. -/
def CheckedEnvelope.select {hash selected request sectionRaw service limits}
    {producer : CheckedSection hash selected request sectionRaw service limits} {original : Originals}
    {inputs : CheckedInputs producer original} (envelope : CheckedEnvelope inputs)
    (project : EnvelopeFields → Option α) :
    Option { result : α // Fields.decodeBytes (fun value => inputs.envelope? value >>= project)
      original.report ablationLimits = some result } := do
  let ⟨result, read⟩ ← (project envelope.fields).attach
  return ⟨result, by simp [Fields.decodeBytes, envelope.parsed, envelope.bound, read]⟩

structure Checked {hash selected request sectionRaw service limits}
    (producer : CheckedSection hash selected request sectionRaw service limits) (original : Originals)
    extends CheckedInputs producer original where
  witness : Witness
  reportRead : Fields.decodeBytes (report? original.requestPin ablation.prior selected producer.target
      ablation.chart (calendarDomain ablation.chart producer.producer.domain))
    original.report ablationLimits = some witness
  first : Point
  second : Point
  firstFound : ((positionWindows ablation.chart producer.producer.domain windows producer.observed.positions).find?
      fun point => point.position == witness.lowerPosition) = some first
  secondFound : ((positionWindows ablation.chart producer.producer.domain windows producer.observed.positions).find?
      fun point => point.position == witness.upperPosition) = some second
  conflict : first.depth ≤ second.depth ∧ first.band.lower = witness.required ∧
    second.band.upper = witness.available ∧ witness.available < witness.required

def Checked.points {hash selected request sectionRaw service limits}
    {producer : CheckedSection hash selected request sectionRaw service limits} {original : Originals}
    (checked : Checked producer original) : List Point :=
  positionWindows checked.ablation.chart producer.producer.domain checked.windows producer.observed.positions

def bindInputs {hash selected request sectionRaw service limits}
    (producer : CheckedSection hash selected request sectionRaw service limits)
    (original : Originals) : Option (CheckedInputs producer original) := do
  let .isTrue requestPinned := inferInstanceAs (Decidable (Pinned hash original.request original.requestPin)) | none
  let .isTrue reportPinned := inferInstanceAs (Decidable (Pinned hash original.report original.reportPin)) | none
  let ⟨ablation, requestRead⟩ ← (Fields.decodeBytes request? original.request ablationLimits).attach
  let .isTrue priorPinned := inferInstanceAs (Decidable (Pinned hash original.prior ablation.prior)) | none
  let .isTrue sectionSelection := inferInstanceAs (Decidable (ablation.sectionRequest = selected)) | none
  guard ([original.requestPin, original.reportPin, ablation.prior, selected,
    producer.target.sectionDigest, producer.target.metadataDigest].Nodup)
  guard (sectionRaw.length ≤ sectionBytes && service.length ≤ sectionBytes)
  let ⟨trajectory, trajectoryRead⟩ ← producer.trajectory.attach
  let .isTrue trajectoryPasses := inferInstanceAs (Decidable (trajectory.passes = true)) | none
  guard (trajectory.positions ≤ 4096)
  let ids := producer.observed.positions.map Position.index
  guard (List.Perm (ablation.weights.map Prod.fst) ids)
  let ⟨windows, priorRead⟩ ←
    (Fields.decodeBytes (prior? producer.observed.profile ablation.chart) original.prior priorLimits).attach
  guard (windows.all fun item => ids.contains item.1)
  return ⟨ablation, windows, requestPinned, priorPinned, reportPinned, requestRead, priorRead, sectionSelection,
    trajectory, trajectoryRead, trajectoryPasses⟩

def checkEnvelope {hash selected request sectionRaw service limits}
    (producer : CheckedSection hash selected request sectionRaw service limits)
    {original : Originals} {inputs : CheckedInputs producer original}
    (envelope : CheckedEnvelope inputs) : Option (Checked producer original) := do
  let ablation := inputs.ablation
  let windows := inputs.windows
  let ⟨witness, reportRead⟩ ← envelope.select witness?
  let points := positionWindows ablation.chart producer.producer.domain windows producer.observed.positions
  let ⟨first, firstFound⟩ ← (points.find? fun point => point.position == witness.lowerPosition).attach
  let ⟨second, secondFound⟩ ← (points.find? fun point => point.position == witness.upperPosition).attach
  if conflict : first.depth ≤ second.depth ∧ first.band.lower = witness.required ∧
      second.band.upper = witness.available ∧ witness.available < witness.required then
    return ⟨inputs, witness, reportRead, first, second, firstFound, secondFound, conflict⟩
  else none

def check {hash selected request sectionRaw service limits}
    (producer : CheckedSection hash selected request sectionRaw service limits)
    (original : Originals) : Option (Checked producer original) := do
  let inputs ← bindInputs producer original
  let envelope ← inputs.readEnvelope
  checkEnvelope producer envelope

/-- An original contradictory lower bound at a no-deeper point precludes any
whole age vector satisfying both clipped prior bounds and depth order. -/
theorem Checked.infeasible {hash selected request sectionRaw service limits}
    {producer : CheckedSection hash selected request sectionRaw service limits} {original : Originals}
    (checked : Checked producer original) (age : Nat → ℚ) :
    ¬ (BoundsHold checked.points age ∧ Ordered checked.points age) := by
  rintro ⟨bounds, ordered⟩
  have first := List.mem_of_find?_eq_some checked.firstFound
  have second := List.mem_of_find?_eq_some checked.secondFound
  obtain ⟨depth, lower, upper, impossible⟩ := checked.conflict
  have reachable := (bounds checked.first first).1.trans
    ((ordered checked.first first checked.second second depth).trans (bounds checked.second second).2)
  rw [lower, upper] at reachable
  exact (not_lt_of_ge reachable) impossible

#print axioms Checked.infeasible

end GeoLean.OneStrata.R03.PriorContradiction

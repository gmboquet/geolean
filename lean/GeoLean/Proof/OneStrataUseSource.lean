import GeoLean.Proof.OneStrataDecimal
import GeoLean.Proof.ControlledStudyOriginals
import GeoLean.Wire.Fields

/-! Selected original OneStrata section, service metadata and semantic request.
The retained release labels and arithmetic do not authenticate a checkpoint or
supply an independent dating observation. -/
namespace GeoLean.Proof.OneStrataUseSource

open GeoLean.Proof.ControlledStudyOriginals (Hasher Pinned)

structure Request where
  profile : String
  release : String
  timeAxis : String
  sectionDigest : String
  metadataDigest : String
  deriving DecidableEq

private def requestText? : GeoLean.Wire.Value → Option String
  | .string value => if value.isEmpty then none else some value
  | _ => none

private def requestDigest? (value : GeoLean.Wire.Value) : Option String := do
  let digest ← requestText? value
  if GeoLean.Wire.Graph.digestSyntax digest then some digest else none

def request? (value : GeoLean.Wire.Value) : Option Request := do
  let fields ← GeoLean.Wire.Fields.object? ["format", "profile_id", "release_id", "time_axis",
    "section_sha256", "metadata_sha256"] value
  let read := GeoLean.Wire.Fields.field? fields
  GeoLean.Wire.Fields.literal? "scicert-onestrata-section-request/1" (← read "format")
  let axis ← requestText? (← read "time_axis")
  unless axis == "Ma, larger is older" do none
  some ⟨← requestText? (← read "profile_id"), ← requestText? (← read "release_id"), axis,
    ← requestDigest? (← read "section_sha256"), ← requestDigest? (← read "metadata_sha256")⟩

def requestLimits : GeoLean.Wire.Limits :=
  ⟨4096, 4, 32, 256⟩

open OneStrataDecimal (Value decodeBytes)

private def object? : Value → Option (List (String × Value))
  | .object fields => some fields
  | _ => none

private def array? : Value → Option (List Value)
  | .array values => some values
  | _ => none

private def text? : Value → Option String
  | .string text => if text.isEmpty then none else some text
  | _ => none

private def number? : Value → Option ℚ
  | .number amount => some amount
  | _ => none

private def flag? : Value → Option Bool
  | .bool flag => some flag
  | _ => none

private def natural? (value : Value) : Option Nat := do
  let n ← number? value
  if n.den = 1 ∧ 0 ≤ n.num then some n.num.toNat else none

private def nonnegative? (value : Value) : Option ℚ := do
  let number ← number? value
  if 0 ≤ number then some number else none

private def positive? (value : Value) : Option ℚ := do
  let number ← number? value
  if 0 < number then some number else none

private def optional? (read : Value → Option α) : Option Value → Option (Option α)
  | none | some .null => some none
  | some value => some <$> read value

structure Interval where
  lower : ℚ
  upper : ℚ
  deriving DecidableEq

private def interval? (value : Value) : Option Interval := do
  let [.number lower, .number upper] ← array? value | none
  if lower ≤ upper then some ⟨lower, upper⟩ else none

structure Release where
  id : String
  schema : String
  run : String
  sectionCount : Nat
  positionCount : Nat
  predictionsPath : String
  summaryPath : String
  checkpoint : String
  codeRevision : String
  implementation : String
  architecture : Nat
  deriving DecidableEq

private def release? (value : Value) : Option Release := do
  let fields ← object? value
  let model ← object? (← fields.lookup "model")
  let schema ← text? (← fields.lookup "schema_version")
  unless schema == "parquet-release-v1" do none
  some ⟨← text? (← fields.lookup "release_id"), schema, ← text? (← fields.lookup "run_label"),
    ← natural? (← fields.lookup "section_count"), ← natural? (← fields.lookup "position_count"),
    ← text? (← fields.lookup "predictions_path"), ← text? (← fields.lookup "summary_path"),
    ← text? (← model.lookup "checkpoint"), ← text? (← model.lookup "code_git_commit"),
    ← text? (← model.lookup "model_impl"), ← natural? (← model.lookup "arch_version")⟩

structure WindowSettings where
  mode : String
  sigma : ℚ
  clip : ℚ
  outlierFraction : ℚ
  outlierSigma : ℚ

structure InferenceSettings where
  batchImplementation : String
  onlineImplementation : String
  intervalAlpha : ℚ
  pointEstimate : String
  priorWeights : List (String × ℚ)
  linearSigma : ℚ
  window : WindowSettings
  sectionTemperature : ℚ
  zoneDelay : ℚ
  anchorPolicy : String
  anchorWeight : ℚ
  anchorSigma : ℚ
  durationWeight : ℚ
  sectionWeight : ℚ

private def windowSettings? (value : Value) : Option WindowSettings := do
  let fields ← object? value
  let outlier ← nonnegative? (← fields.lookup "outlier_fraction")
  unless outlier ≤ 1 do none
  some ⟨← text? (← fields.lookup "mode"), ← positive? (← fields.lookup "sigma_ma"),
    ← nonnegative? (← fields.lookup "clip"), outlier, ← positive? (← fields.lookup "outlier_sigma_ma")⟩

private def inferenceSettings? (value : Value) : Option InferenceSettings := do
  let fields ← object? value
  let alpha ← positive? (← fields.lookup "interval_alpha")
  unless alpha < 1 do none
  let declaredPriors ← object? (← fields.lookup "prior_strength")
  unless 0 < declaredPriors.length && declaredPriors.length ≤ 32 do none
  let priors ← declaredPriors.mapM fun (name, weight) => do
    unless !name.isEmpty do none
    some (name, ← nonnegative? weight)
  some ⟨← text? (← fields.lookup "implementation"), ← text? (← fields.lookup "online_implementation"), alpha,
    ← text? (← fields.lookup "point_estimate"), priors, ← positive? (← fields.lookup "linear_age_prior_sigma_ma"),
    ← windowSettings? (← fields.lookup "window_evidence"), ← positive? (← fields.lookup "section_temperature"),
    ← nonnegative? (← fields.lookup "zone_fad_delay_tau_ma"), ← text? (← fields.lookup "anchor_conflict_policy"),
    ← nonnegative? (← fields.lookup "anchor_violation_weight"), ← positive? (← fields.lookup "anchor_violation_sigma_ma"),
    ← nonnegative? (← fields.lookup "duration_prior_weight"), ← nonnegative? (← fields.lookup "section_prior_weight")⟩

structure Service where
  name : String
  apiPrefix : String
  release : Release
  configuredCheckpoint : String
  inferenceSource : String
  onlineReady : Bool
  domain : Interval
  step : ℚ
  bins : Nat
  inference : InferenceSettings

def service? (value : Value) : Option Service := do
  let fields ← object? value
  let model ← object? (← fields.lookup "model")
  let release ← release? (← model.lookup "release")
  let implementation ← text? (← model.lookup "model_impl")
  let version ← natural? (← model.lookup "arch_version")
  unless implementation == release.implementation && version == release.architecture do none
  let lower ← number? (← model.lookup "time_min")
  let upper ← number? (← model.lookup "time_max")
  let step ← number? (← model.lookup "time_step")
  let bins ← natural? (← model.lookup "num_time_bins")
  unless 0 ≤ lower && lower < upper && 0 < step && 0 < bins do none
  some ⟨← text? (← fields.lookup "service_name"), ← text? (← fields.lookup "api_prefix"), release,
    ← text? (← model.lookup "checkpoint"), ← text? (← model.lookup "inference_source"),
    ← flag? (← model.lookup "online_model_ready"), ⟨lower, upper⟩, step, bins,
    ← inferenceSettings? (← model.lookup "inference")⟩

structure Position where
  index : Nat
  label : String
  token : String
  height : ℚ
  rawAge : ℚ
  adjustedAge : ℚ
  reportedInterval : Interval
  suppliedWindow : Option Interval
  linearPrior : Option ℚ
  globalEnvelope : Option Interval
  quality : String
  deriving DecidableEq

private def position? (value : Value) (row : Nat) : Option Position := do
  let fields ← object? value
  let index ← natural? (← fields.lookup "index")
  unless index == row + 1 do none
  let lower ← number? (← fields.lookup "time_mono_lower_ma")
  let upper ← number? (← fields.lookup "time_mono_upper_ma")
  unless lower ≤ upper do none
  let validWindow ← flag? (← fields.lookup "time_window_valid")
  let supplied ← if validWindow then some <$> (fields.lookup "time_window_ma" >>= interval?) else some none
  some ⟨index, ← text? (← fields.lookup "fossil"), ← text? (← fields.lookup "token"),
    ← number? (← fields.lookup "height"), ← number? (← fields.lookup "time_raw_ma"),
    ← number? (← fields.lookup "time_mono_ma"), ⟨lower, upper⟩, supplied,
    ← optional? number? (fields.lookup "linear_age_prior_ma"),
    ← optional? interval? (fields.lookup "global_envelope_ma"), ← text? (← fields.lookup "qc_tag")⟩

structure Summary where
  oldest : ℚ
  youngest : ℚ
  bottom : ℚ
  top : ℚ
  span : ℚ
  normal : Nat
  outlier : Nat
  other : Nat
  deriving DecidableEq

private def summary? (ages quality : Value) : Option Summary := do
  let age ← object? ages
  let qc ← object? quality
  some ⟨← number? (← age.lookup "oldest_ma"), ← number? (← age.lookup "youngest_ma"),
    ← number? (← age.lookup "bottom_age_ma"), ← number? (← age.lookup "top_age_ma"),
    ← number? (← age.lookup "span_ma"), ← natural? (← qc.lookup "normal_count"),
    ← natural? (← qc.lookup "outlier_count"), ← natural? (← qc.lookup "other_count")⟩

structure Section where
  profile : String
  name : String
  axis : String
  release : Release
  positions : List Position
  suppliedWindows : Nat
  reportedAgeRange : Interval
  reportedHeightRange : Interval
  reportedProfileInterval : Option Interval
  declaredSummary : Summary

def section? (value : Value) : Option Section := do
  let fields ← object? value
  let positions ← array? (← fields.lookup "positions")
  let length ← natural? (← fields.lookup "sequence_length")
  let heights ← flag? (← fields.lookup "used_heights")
  unless heights && length == positions.length && 0 < length && length ≤ 65536 do none
  let rows ← positions.zipIdx.mapM fun (item, index) => position? item index
  let windows ← natural? (← fields.lookup "used_time_windows")
  unless windows == (rows.filter fun row => row.suppliedWindow.isSome).length do none
  let heightMin ← number? (← fields.lookup "height_min")
  let heightMax ← number? (← fields.lookup "height_max")
  unless heightMin ≤ heightMax do none
  some ⟨← text? (← fields.lookup "profile_id"), ← text? (← fields.lookup "profile_name"),
    ← text? (← fields.lookup "time_axis_convention"), ← release? (← fields.lookup "release"),
    rows, windows, ← interval? (← fields.lookup "profile_range_ma"), ⟨heightMin, heightMax⟩,
    ← optional? interval? (fields.lookup "profile_range_ci_ma"),
    ← summary? (← fields.lookup "profile_summary") (← fields.lookup "qc_summary")⟩

structure CheckedSection (hash : Hasher) (selected : String) (request sectionRaw service : List UInt8)
    (limits : GeoLean.Wire.Limits) where
  target : Request
  observed : Section
  producer : Service
  requestPinned : Pinned hash request selected
  sectionPinned : Pinned hash sectionRaw target.sectionDigest
  servicePinned : Pinned hash service target.metadataDigest
  requestRead : GeoLean.Wire.Fields.decodeBytes request? request requestLimits = some target
  sectionRead : (decodeBytes sectionRaw limits).bind section? = some observed
  serviceRead : (decodeBytes service limits).bind service? = some producer
  subject : observed.profile = target.profile ∧ observed.axis = target.timeAxis ∧
    observed.release.id = target.release ∧ observed.release = producer.release

def bind (hash : Hasher) (selected : String) (request sectionRaw service : List UInt8)
    (limits : GeoLean.Wire.Limits) : Option (CheckedSection hash selected request sectionRaw service limits) := do
  let .isTrue requestPinned := inferInstanceAs (Decidable (Pinned hash request selected)) | none
  let ⟨target, requestRead⟩ ← (GeoLean.Wire.Fields.decodeBytes request? request requestLimits).attach
  let .isTrue sectionPinned := inferInstanceAs (Decidable (Pinned hash sectionRaw target.sectionDigest)) | none
  let .isTrue servicePinned := inferInstanceAs (Decidable (Pinned hash service target.metadataDigest)) | none
  let ⟨observed, sectionRead⟩ ← ((decodeBytes sectionRaw limits).bind section?).attach
  let ⟨producer, serviceRead⟩ ← ((decodeBytes service limits).bind service?).attach
  if subject : observed.profile = target.profile ∧ observed.axis = target.timeAxis ∧
      observed.release.id = target.release ∧ observed.release = producer.release then
    some ⟨target, observed, producer, requestPinned, sectionPinned, servicePinned, requestRead, sectionRead, serviceRead, subject⟩
  else none

theorem CheckedSection.original_identity {hash selected request sectionRaw service limits}
    (checked : CheckedSection hash selected request sectionRaw service limits) :
    Pinned hash request selected ∧ Pinned hash sectionRaw checked.target.sectionDigest ∧
    Pinned hash service checked.target.metadataDigest ∧
    (∃ value, decodeBytes sectionRaw limits = some value ∧ section? value = some checked.observed) ∧
    (∃ value, decodeBytes service limits = some value ∧ service? value = some checked.producer) ∧
    checked.observed.profile = checked.target.profile ∧ checked.observed.axis = checked.target.timeAxis ∧
    checked.observed.release.id = checked.target.release ∧ checked.observed.release = checked.producer.release := by
  exact ⟨checked.requestPinned, checked.sectionPinned, checked.servicePinned,
    Option.bind_eq_some_iff.mp checked.sectionRead, Option.bind_eq_some_iff.mp checked.serviceRead, checked.subject⟩

def Interval.contains (band : Interval) (value : ℚ) : Bool :=
  decide (band.lower ≤ value ∧ value ≤ band.upper)

inductive TrajectoryIssue where
  | decreasingHeight (position : Nat)
  | adjustedReversal (position : Nat)
  | pointOutsideInterval (position : Nat)
  | outsideDomain (position : Nat)
  | sectionRangeMismatch
  deriving DecidableEq

def TrajectoryIssue.position : TrajectoryIssue → Option Nat
  | .decreasingHeight position | .adjustedReversal position | .pointOutsideInterval position
  | .outsideDomain position => some position
  | .sectionRangeMismatch => none

def TrajectoryIssue.code : TrajectoryIssue → String
  | .decreasingHeight _ => "DECREASING_HEIGHT"
  | .adjustedReversal _ => "ADJUSTED_AGE_REVERSAL"
  | .pointOutsideInterval _ => "POINT_OUTSIDE_REPORTED_INTERVAL"
  | .outsideDomain _ => "AGE_OUTSIDE_ADVERTISED_DOMAIN"
  | .sectionRangeMismatch => "SECTION_RANGE_MISMATCH"

private def rowChecks (domain : Interval) (before : Option Position) (row : Position) :
    List (TrajectoryIssue × Bool) :=
  let ordered := before.toList.flatMap fun previous =>
    [(.decreasingHeight row.index, decide (previous.height ≤ row.height)),
      (.adjustedReversal row.index, decide (row.adjustedAge ≤ previous.adjustedAge))]
  ordered ++ [(.pointOutsideInterval row.index, row.reportedInterval.contains row.adjustedAge),
    (.outsideDomain row.index, domain.contains row.reportedInterval.lower &&
      domain.contains row.reportedInterval.upper && domain.contains row.rawAge && domain.contains row.adjustedAge)]

private def positionRange (first : Position) (rest : List Position) (project : Position → ℚ) : Interval :=
  rest.foldl (fun range row => ⟨min range.lower (project row), max range.upper (project row)⟩)
    ⟨project first, project first⟩

structure Trajectory where
  checks : List (TrajectoryIssue × Bool)
  rawReversals : List Nat
  windowMisses : List Nat
  positions : Nat
  validWindows : Nat
  rawRange : Interval
  adjustedRange : Interval
  heightRange : Interval

def Trajectory.issues (observation : Trajectory) : List TrajectoryIssue :=
  observation.checks.filterMap fun (issue, satisfied) => if satisfied then none else some issue

def Trajectory.passes (observation : Trajectory) : Bool :=
  observation.checks.all Prod.snd

theorem Trajectory.passes_iff (observation : Trajectory) : observation.passes = true ↔
    ∀ check ∈ observation.checks, check.2 = true := List.all_eq_true

/-- The axis is Ma with older ages increasing. As reported height increases,
    an adjusted age increase is therefore recorded as a reversal. -/
def evaluateTrajectory (observed : Section) (producer : Service) : Option Trajectory := do
  let first :: rest := observed.positions | none
  let observations := (none :: observed.positions.map some).zip observed.positions
  let checks := observations.flatMap fun (previous, current) => rowChecks producer.domain previous current
  let rawReversals := (observed.positions.zip rest).filterMap fun (previous, current) =>
    if previous.rawAge < current.rawAge then some current.index else none
  let windowMisses := observed.positions.filterMap fun position => do
    let window ← position.suppliedWindow
    if window.contains position.adjustedAge then none else some position.index
  let adjusted := positionRange first rest Position.adjustedAge
  let checks := checks ++ [(.sectionRangeMismatch, adjusted == observed.reportedAgeRange)]
  some ⟨checks, rawReversals, windowMisses, observed.positions.length, observed.suppliedWindows,
    positionRange first rest Position.rawAge, adjusted, positionRange first rest Position.height⟩

def CheckedSection.trajectory {hash selected request sectionRaw service limits}
    (checked : CheckedSection hash selected request sectionRaw service limits) : Option Trajectory :=
  evaluateTrajectory checked.observed checked.producer

theorem CheckedSection.trajectory_originals {hash selected request sectionRaw service limits}
    (checked : CheckedSection hash selected request sectionRaw service limits) {result : Trajectory}
    (evaluated : checked.trajectory = some result) :
    Pinned hash request selected ∧ Pinned hash sectionRaw checked.target.sectionDigest ∧
    Pinned hash service checked.target.metadataDigest ∧
    evaluateTrajectory checked.observed checked.producer = some result :=
  ⟨checked.requestPinned, checked.sectionPinned, checked.servicePinned, evaluated⟩

structure PositionDescription where
  index : Nat
  adjustedMinusRaw : ℚ
  intervalWidth : ℚ
  distanceToWindow : Option ℚ
  adjustedMinusPrior : Option ℚ
  withinGlobalEnvelope : Option Bool

private def positionDescription (position : Position) : PositionDescription :=
  ⟨position.index, position.adjustedAge - position.rawAge,
    position.reportedInterval.upper - position.reportedInterval.lower,
    position.suppliedWindow.map (fun window =>
      max 0 (max (window.lower - position.adjustedAge) (position.adjustedAge - window.upper))),
    position.linearPrior.map (position.adjustedAge - ·),
    position.globalEnvelope.map (·.contains position.adjustedAge)⟩

structure SummaryDifferences where
  oldest : ℚ
  youngest : ℚ
  bottom : ℚ
  top : ℚ
  span : ℚ
  normal : Int
  outlier : Int
  other : Int

structure DescriptiveReport where
  rows : List PositionDescription
  settings : InferenceSettings
  adjustedIntervalHull : Interval
  profileIntervalMatches : Option Bool
  heightRangeMatches : Bool
  differences : SummaryDifferences
  gridSpanDifference : ℚ

/-- Producer settings and discrepancies between original published summaries and
    exact source arithmetic. These values describe the output, its imposed
    settings and intervals rather than an independently dated assessment. -/
def describeSection (observed : Section) (producer : Service) : Option DescriptiveReport := do
  let first :: rest := observed.positions | none
  let last ← observed.positions.getLast?
  let adjusted := positionRange first rest Position.adjustedAge
  let heights := positionRange first rest Position.height
  let hull := rest.foldl (fun band row =>
    ⟨min band.lower row.reportedInterval.lower, max band.upper row.reportedInterval.upper⟩) first.reportedInterval
  let normal := observed.positions.countP (fun row => row.quality == "normal")
  let outlier := observed.positions.countP (fun row => row.quality == "outlier")
  let other := observed.positions.length - normal - outlier
  let declared := observed.declaredSummary
  let differences : SummaryDifferences :=
    ⟨declared.oldest - adjusted.upper, declared.youngest - adjusted.lower,
      declared.bottom - first.adjustedAge, declared.top - last.adjustedAge,
      declared.span - (adjusted.upper - adjusted.lower), (declared.normal : Int) - (normal : Int),
      (declared.outlier : Int) - (outlier : Int), (declared.other : Int) - (other : Int)⟩
  some ⟨observed.positions.map positionDescription, producer.inference, hull,
    observed.reportedProfileInterval.map (· == hull), observed.reportedHeightRange == heights,
    differences, (producer.domain.upper - producer.domain.lower) - (producer.bins : ℚ) * producer.step⟩

def CheckedSection.descriptive {hash selected request sectionRaw service limits}
    (checked : CheckedSection hash selected request sectionRaw service limits) : Option DescriptiveReport :=
  describeSection checked.observed checked.producer

theorem CheckedSection.descriptive_originals {hash selected request sectionRaw service limits}
    (checked : CheckedSection hash selected request sectionRaw service limits) {result : DescriptiveReport}
    (evaluated : checked.descriptive = some result) :
    Pinned hash request selected ∧ Pinned hash sectionRaw checked.target.sectionDigest ∧
    Pinned hash service checked.target.metadataDigest ∧
    describeSection checked.observed checked.producer = some result :=
  ⟨checked.requestPinned, checked.sectionPinned, checked.servicePinned, evaluated⟩

#print axioms CheckedSection.original_identity
#print axioms CheckedSection.trajectory_originals
#print axioms Trajectory.passes_iff
#print axioms CheckedSection.descriptive_originals

end GeoLean.Proof.OneStrataUseSource

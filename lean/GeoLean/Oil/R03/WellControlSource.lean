import GeoLean.Oil.R03.WellControlVolumes
import GeoLean.Scientific.Measures
import GeoLean.Wire.Fields

/-! Reopen the selected Oil R03 registration, schedule, two branch traces and
the reported projection. The host supplies the authorized digest selection
and proves source custody. Independent field and causal premises remain open. -/
namespace GeoLean.Oil.R03.WellControlSource

open GeoLean.Oil.R03.WellControlVolumes
open GeoLean.Wire GeoLean.Wire.Fields

structure Scope where
  well : String
  completion : String
  meter : String
  frame : String
  epoch : String
  surfaceBasis : String
  deriving DecidableEq

structure SourcePins where
  schedule : String
  model : String
  calibration : String
  deriving DecidableEq

structure Pins where
  sources : SourcePins
  baseline : String
  changed : String
  deriving DecidableEq

structure Selection where
  registration : String
  originals : Pins

structure Registration where
  scope : Scope
  issue : ℚ
  horizon : Window
  phases : List String
  oil : String
  tolerance : ℚ
  pins : Pins
  deriving DecidableEq

structure Schedule where
  scope : Scope
  issue : ℚ
  stages : List ScheduledStage
  deriving DecidableEq

structure Trace where
  scope : Scope
  branch : Branch
  pins : SourcePins
  stages : List (List Bin)
  deriving DecidableEq

structure StageReport where
  name : String
  window : Window
  branches : Branches BranchReport
  effect : PhaseBands
  deriving DecidableEq

structure Result where
  registration : String
  originals : Pins
  scope : Scope
  issue : ℚ
  horizon : Window
  stages : List StageReport
  production : Branches PhaseBands
  effect : PhaseBands
  decision : Decision
  deriving DecidableEq

def wireLimits : Limits := { bytes := 2097152, depth := 16, nodes := 145000 }

private def controlMode : String := "SURFACE_OIL_RATE"

private def isAlphaNumeric (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9')

private def identifier? : Value → Option String
  | .string text => do
    let first :: rest := text.toList | none
    guard (isAlphaNumeric first && rest.length < 128
      && rest.all (fun c => isAlphaNumeric c || ['_', '.', ':', '/', '-'].contains c))
    return text
  | _ => none

private def digest? : Value → Option String
  | .string text => do
    guard (GeoLean.Scientific.Measures.digestSyntax text)
    return text
  | _ => none

private def scope? (value : Value) : Option Scope := do
  let fields ← object? ["well_id", "completion_id", "meter_support_id", "frame_id", "time_epoch",
    "surface_basis_id"] value
  return ⟨← identifier? (← field? fields "well_id"), ← identifier? (← field? fields "completion_id"),
    ← identifier? (← field? fields "meter_support_id"), ← identifier? (← field? fields "frame_id"),
    ← identifier? (← field? fields "time_epoch"), ← identifier? (← field? fields "surface_basis_id")⟩

private def sourcePins (fields : List (String × Value)) : Option SourcePins := do
  return ⟨← digest? (← field? fields "schedule"), ← digest? (← field? fields "model"),
    ← digest? (← field? fields "calibration")⟩

private def pins? (value : Value) : Option Pins := do
  let fields ← object? ["schedule", "model", "calibration", "baseline", "changed"] value
  return ⟨← sourcePins fields, ← digest? (← field? fields "baseline"),
    ← digest? (← field? fields "changed")⟩

private def window? : Value → Option Window
  | .array [start, finish] => do
    let first ← rational? 256 start
    let last ← rational? 256 finish
    if positive : first < last then some ⟨first, last, positive⟩ else none
  | _ => none

private def band? (bits : Nat) (nonnegative : Bool) : Value → Option Band
  | .array [lower, upper] => do
    let low ← rational? bits lower
    let high ← rational? bits upper
    guard (low ≤ high ∧ (nonnegative = true → 0 ≤ low))
    return ⟨low, high⟩
  | _ => none

private def phaseBands? (phases : List String) (bits : Nat) (nonnegative : Bool)
    (value : Value) : Option PhaseBands := do
  let fields ← object? phases value
  phases.mapM fun phase => do
    let band ← band? bits nonnegative (← field? fields phase)
    return (phase, band)

private def branches? (decode : Value → Option α) (value : Value) : Option (Branches α) := do
  let fields ← object? ["baseline", "changed"] value
  return ⟨← decode (← field? fields "baseline"), ← decode (← field? fields "changed")⟩

def decodeRegistration (value : Value) : Option Registration := do
  let fields ← object? ["format", "scope", "issue_time_s", "window_s", "phase_ids", "oil_phase_id",
    "oil_rate_tolerance_m3_s", "originals"] value
  literal? "scicert-oil-r03-well-controls-registration/1" (← field? fields "format")
  let .array phaseInputs ← field? fields "phase_ids" | none
  guard (0 < phaseInputs.length ∧ phaseInputs.length ≤ 8)
  let phases ← phaseInputs.mapM identifier?
  return ⟨← scope? (← field? fields "scope"), ← rational? 256 (← field? fields "issue_time_s"),
    ← window? (← field? fields "window_s"), phases, ← identifier? (← field? fields "oil_phase_id"),
    ← rational? 256 (← field? fields "oil_rate_tolerance_m3_s"), ← pins? (← field? fields "originals")⟩

private def stage? (value : Value) : Option ScheduledStage := do
  let fields ← object? ["id", "window_s", "target_oil_rate_m3_s"] value
  let targets ← branches? (rational? 256) (← field? fields "target_oil_rate_m3_s")
  guard (0 < targets.baseline ∧ 0 < targets.changed)
  return ⟨← identifier? (← field? fields "id"), ← window? (← field? fields "window_s"), targets⟩

def decodeSchedule (value : Value) : Option Schedule := do
  let fields ← object? ["format", "scope", "issue_time_s", "mode", "stages"] value
  literal? "scicert-oil-r03-well-controls-schedule/1" (← field? fields "format")
  literal? controlMode (← field? fields "mode")
  let .array rows ← field? fields "stages" | none
  guard (0 < rows.length ∧ rows.length ≤ 64)
  return ⟨← scope? (← field? fields "scope"), ← rational? 256 (← field? fields "issue_time_s"),
    ← rows.mapM stage?⟩

private def branch? : Value → Option Branch
  | .string "baseline" => some .baseline
  | .string "changed" => some .changed
  | _ => none

private def bin? (phases : List String) (value : Value) : Option Bin := do
  let fields ← object? ["window_s", "active_mode", "mean_phase_rate_m3_s"] value
  literal? controlMode (← field? fields "active_mode")
  return ⟨← window? (← field? fields "window_s"),
    ← phaseBands? phases 256 true (← field? fields "mean_phase_rate_m3_s")⟩

def decodeTrace (phases stages : List String) (value : Value) : Option Trace := do
  let fields ← object? ["format", "scope", "branch", "source_pins", "stages"] value
  literal? "scicert-oil-r03-well-controls-trace/1" (← field? fields "format")
  let sources ← object? ["schedule", "model", "calibration"] (← field? fields "source_pins")
  let rows ← object? stages (← field? fields "stages")
  let bins ← stages.mapM fun name => do
    let .array values ← field? rows name | none
    guard (0 < values.length ∧ values.length ≤ 32)
    values.mapM (bin? phases)
  return ⟨← scope? (← field? fields "scope"), ← branch? (← field? fields "branch"),
    ← sourcePins sources, bins⟩

private def decision? : Value → Option Decision
  | .string "WITHIN_TOLERANCE" => some .within
  | .string "OUTSIDE_TOLERANCE" => some .outside
  | .string "UNRESOLVED" => some .unresolved
  | _ => none

private def branchReport? (phases : List String) (value : Value) : Option BranchReport := do
  let fields ← object? ["target_oil_rate_m3_s", "mean_oil_rate_m3_s", "oil_rate_residual_m3_s",
    "oil_rate_tolerance_m3_s", "production_m3", "decision"] value
  return ⟨← rational? 256 (← field? fields "target_oil_rate_m3_s"),
    ← band? 8192 true (← field? fields "mean_oil_rate_m3_s"),
    ← band? 8192 false (← field? fields "oil_rate_residual_m3_s"),
    ← rational? 256 (← field? fields "oil_rate_tolerance_m3_s"),
    ← phaseBands? phases 8192 true (← field? fields "production_m3"),
    ← decision? (← field? fields "decision")⟩

private def stageReport? (phases : List String) (value : Value) : Option StageReport := do
  let fields ← object? ["id", "window_s", "branches", "changed_minus_baseline_m3"] value
  return ⟨← identifier? (← field? fields "id"), ← window? (← field? fields "window_s"),
    ← branches? (branchReport? phases) (← field? fields "branches"),
    ← phaseBands? phases 8192 false (← field? fields "changed_minus_baseline_m3")⟩

def decodeResult (phases : List String) (value : Value) : Option Result := do
  let fields ← object? ["format", "registration_sha256", "originals", "scope", "issue_time_s",
    "window_s", "stages", "production_m3", "changed_minus_baseline_m3", "decision",
    "native_kernel_checked", "physical_qualification_established"] value
  literal? "scicert-oil-r03-well-controls-result/1" (← field? fields "format")
  let .bool false ← field? fields "native_kernel_checked" | none
  let .bool false ← field? fields "physical_qualification_established" | none
  return ⟨← digest? (← field? fields "registration_sha256"), ← pins? (← field? fields "originals"),
    ← scope? (← field? fields "scope"), ← rational? 256 (← field? fields "issue_time_s"),
    ← window? (← field? fields "window_s"), ← array? (stageReport? phases) (← field? fields "stages"),
    ← branches? (phaseBands? phases 8192 true) (← field? fields "production_m3"),
    ← phaseBands? phases 8192 false (← field? fields "changed_minus_baseline_m3"),
    ← decision? (← field? fields "decision")⟩

private def traceCovers : List ScheduledStage → List (List Bin) → Bool
  | [], [] => true
  | stage :: rest, bins :: tail =>
    !bins.isEmpty && covers stage.window.start stage.window.finish (bins.map Bin.window) && traceCovers rest tail
  | _, _ => false

def Admitted (selection : Selection) (registered : Registration) (schedule : Schedule)
    (baseline changed : Trace) : Prop :=
  registered.pins = selection.originals ∧
  [selection.registration, selection.originals.sources.schedule, selection.originals.sources.model,
    selection.originals.sources.calibration, selection.originals.baseline, selection.originals.changed].Nodup ∧
  registered.phases.Nodup ∧ registered.oil ∈ registered.phases ∧
  registered.issue ≤ registered.horizon.start ∧ 0 ≤ registered.tolerance ∧
  schedule.scope = registered.scope ∧ schedule.issue = registered.issue ∧
  (schedule.stages.map ScheduledStage.name).Nodup ∧
  covers registered.horizon.start registered.horizon.finish (schedule.stages.map ScheduledStage.window) = true ∧
  schedule.stages.any (fun stage => stage.targets.baseline != stage.targets.changed) = true ∧
  baseline.scope = registered.scope ∧ changed.scope = registered.scope ∧
  baseline.branch = .baseline ∧ changed.branch = .changed ∧
  baseline.pins = registered.pins.sources ∧ changed.pins = registered.pins.sources ∧
  traceCovers schedule.stages baseline.stages = true ∧ traceCovers schedule.stages changed.stages = true

instance (selection : Selection) (registered : Registration) (schedule : Schedule) (baseline changed : Trace) :
    Decidable (Admitted selection registered schedule baseline changed) := by
  unfold Admitted
  infer_instance

def projectStage (registration : Registration) (stage : ScheduledStage) (baseline changed : List Bin) : StageReport :=
  let base := projectBranch registration.phases registration.oil stage.window baseline
    stage.targets.baseline registration.tolerance
  let altered := projectBranch registration.phases registration.oil stage.window changed
    stage.targets.changed registration.tolerance
  ⟨stage.name, stage.window, ⟨base, altered⟩, effectBands registration.phases base.production altered.production⟩

def project (selected : Selection) (registration : Registration) (schedule : Schedule)
    (baseline changed : Trace) : Result :=
  let rows := (schedule.stages.zip (baseline.stages.zip changed.stages)).map
    fun (stage, before, after) => projectStage registration stage before after
  let base := volumeBands registration.phases baseline.stages.flatten
  let altered := volumeBands registration.phases changed.stages.flatten
  ⟨selected.registration, selected.originals, registration.scope, registration.issue, registration.horizon,
    rows, ⟨base, altered⟩, effectBands registration.phases base altered,
    combineDecisions (rows.flatMap fun row => [row.branches.baseline.decision, row.branches.changed.decision])⟩

structure Documents where
  registration : List UInt8
  schedule : List UInt8
  baseline : List UInt8
  changed : List UInt8
  result : List UInt8

structure Checked (selected : Selection) (documents : Documents) where
  registration : Registration
  schedule : Schedule
  baseline : Trace
  changed : Trace
  result : Result
  originalRegistration : decodeBytes decodeRegistration documents.registration wireLimits = some registration
  originalSchedule : decodeBytes decodeSchedule documents.schedule wireLimits = some schedule
  originalBaseline : decodeBytes (decodeTrace registration.phases (schedule.stages.map ScheduledStage.name))
    documents.baseline wireLimits = some baseline
  originalChanged : decodeBytes (decodeTrace registration.phases (schedule.stages.map ScheduledStage.name))
    documents.changed wireLimits = some changed
  originalResult : decodeBytes (decodeResult registration.phases) documents.result wireLimits = some result
  admitted : Admitted selected registration schedule baseline changed
  exactResult : result = project selected registration schedule baseline changed

private def decoded? (decoder : Value → Option α) (bytes : List UInt8) :
    Option { value // decodeBytes decoder bytes wireLimits = some value } :=
  (decodeBytes decoder bytes wireLimits).attach

private theorem decoded_eq_some {decoder : Value → Option α} {bytes value}
    (exact : decodeBytes decoder bytes wireLimits = some value) :
    decoded? decoder bytes = some ⟨value, exact⟩ :=
  Option.attach_eq_some_iff.mpr exact

def replay (selected : Selection) (documents : Documents) : Option (Checked selected documents) := do
  let registered ← decoded? decodeRegistration documents.registration
  let schedule ← decoded? decodeSchedule documents.schedule
  let readTrace := decodeTrace registered.val.phases (schedule.val.stages.map ScheduledStage.name)
  let baseline ← decoded? readTrace documents.baseline
  let changed ← decoded? readTrace documents.changed
  let result ← decoded? (decodeResult registered.val.phases) documents.result
  if consistent : Admitted selected registered.val schedule.val baseline.val changed.val ∧
      result.val = project selected registered.val schedule.val baseline.val changed.val then
    some ⟨registered.val, schedule.val, baseline.val, changed.val, result.val, registered.property,
      schedule.property, baseline.property, changed.property, result.property, consistent.1, consistent.2⟩
  else none

/-- Check each byte decoder separately before using its equation in replay. -/
theorem replay_eq_some {selected documents} (checked : Checked selected documents) :
    replay selected documents = some checked := by
  obtain ⟨_, _, _, _, _, reg, plan, base, altered, output, admitted, exact⟩ := checked
  simp only [replay, decoded_eq_some reg, decoded_eq_some plan, decoded_eq_some base,
    decoded_eq_some altered, decoded_eq_some output, Bind.bind, Option.bind_some,
    dif_pos (And.intro admitted exact)]

theorem replay_refuses_changed_trace {selected documents registration schedule baseline}
    (reg : decodeBytes decodeRegistration documents.registration wireLimits = some registration)
    (plan : decodeBytes decodeSchedule documents.schedule wireLimits = some schedule)
    (base : decodeBytes (decodeTrace registration.phases (schedule.stages.map ScheduledStage.name))
      documents.baseline wireLimits = some baseline)
    (unreadable : decodeBytes (decodeTrace registration.phases (schedule.stages.map ScheduledStage.name))
      documents.changed wireLimits = none) : replay selected documents = none := by
  have rejected : decoded? (decodeTrace registration.phases (schedule.stages.map ScheduledStage.name))
      documents.changed = none := Option.attach_eq_none_iff.mpr unreadable
  simp only [replay, decoded_eq_some reg, decoded_eq_some plan, decoded_eq_some base, rejected,
    Bind.bind, Option.bind_some, Option.bind_none]

theorem replay_original_projection {selected documents} (checked : Checked selected documents) :
    Admitted selected checked.registration checked.schedule checked.baseline checked.changed ∧
    checked.result = project selected checked.registration checked.schedule checked.baseline checked.changed ∧
    (∃ raw, Grammar.ByteDocument documents.result raw ∧ Grammar.Admissible wireLimits documents.result raw ∧
      decodeResult checked.registration.phases raw = some checked.result) :=
  ⟨checked.admitted, checked.exactResult, decodeBytes_sound checked.originalResult⟩

/-- The two branches may have separate bin-mean enclosures. The difference uses
their full interval subtraction, with no shared-error or causal premise. -/
theorem replay_original_phase_effect {selected documents} (checked : Checked selected documents)
    (phase : String) (known : phase ∈ checked.registration.phases) (baselineMeans changedMeans : Bin → ℝ)
    (base : ∀ bin ∈ checked.baseline.stages.flatten, (phaseBand bin.rates phase).Contains (baselineMeans bin))
    (altered : ∀ bin ∈ checked.changed.stages.flatten, (phaseBand bin.rates phase).Contains (changedMeans bin)) :
    (phaseBand checked.result.effect phase).Contains
      (actualPhaseVolume changedMeans checked.changed.stages.flatten -
        actualPhaseVolume baselineMeans checked.baseline.stages.flatten) := by
  rw [checked.exactResult]
  exact phase_effect_enclosed known _ _ baselineMeans changedMeans base altered

/-- Per-stage mean and residual enclosures must be taken from the exact aligned
schedule row and the corresponding original branch bins. -/
theorem replay_original_stage_residual {selected documents} (checked : Checked selected documents)
    (stage : ScheduledStage) (baseline changed : List Bin)
    (enrolled : (stage, baseline, changed) ∈
      checked.schedule.stages.zip (checked.baseline.stages.zip checked.changed.stages))
    (known : checked.registration.oil ∈ checked.registration.phases) (baselineMeans changedMeans : Bin → ℝ)
    (base : ∀ bin ∈ baseline, (phaseBand bin.rates checked.registration.oil).Contains (baselineMeans bin))
    (altered : ∀ bin ∈ changed, (phaseBand bin.rates checked.registration.oil).Contains (changedMeans bin)) :
    ∃ row ∈ checked.result.stages, row = projectStage checked.registration stage baseline changed ∧
      let baseMean := actualPhaseVolume baselineMeans baseline / (stage.window.duration : ℝ)
      let changedMean := actualPhaseVolume changedMeans changed / (stage.window.duration : ℝ)
      row.branches.baseline.meanOilRate.Contains baseMean ∧
        row.branches.baseline.residual.Contains (baseMean - (stage.targets.baseline : ℝ)) ∧
        row.branches.changed.meanOilRate.Contains changedMean ∧
        row.branches.changed.residual.Contains (changedMean - (stage.targets.changed : ℝ)) ∧
        (row.branches.baseline.decision = .within →
          |baseMean - (stage.targets.baseline : ℝ)| ≤ (checked.registration.tolerance : ℝ)) ∧
        (row.branches.changed.decision = .within →
          |changedMean - (stage.targets.changed : ℝ)| ≤ (checked.registration.tolerance : ℝ)) := by
  have before := stage_oil_residual_enclosed known stage.window baseline stage.targets.baseline
    checked.registration.tolerance baselineMeans base
  have after := stage_oil_residual_enclosed known stage.window changed stage.targets.changed
    checked.registration.tolerance changedMeans altered
  refine ⟨projectStage checked.registration stage baseline changed, ?_, rfl, before.1, before.2, after.1, after.2,
    fun verdict => within_tolerance_sound verdict before.2, fun verdict => within_tolerance_sound verdict after.2⟩
  rw [checked.exactResult]
  exact List.mem_map.mpr ⟨(stage, baseline, changed), enrolled, rfl⟩

#print axioms replay_eq_some
#print axioms replay_original_projection
#print axioms replay_original_phase_effect
#print axioms replay_original_stage_residual

end GeoLean.Oil.R03.WellControlSource

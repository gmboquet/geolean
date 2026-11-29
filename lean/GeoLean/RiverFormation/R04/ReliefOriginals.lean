import GeoLean.RiverFormation.R04.ReliefHistory
import GeoLean.Wire.Fields
import GeoLean.Wire.Graph.EnvelopeTypes

/-! Recompute the River R04 relief report from its original SciCert documents.
The caller measures the original digests and independently selects their order. -/
namespace GeoLean.RiverFormation.R04.ReliefOriginals

open GeoLean.Wire GeoLean.Wire.Fields
open ReliefStages ReliefHistory

structure Original where
  measuredDigest : String
  bytes : List UInt8

structure Documents where
  request : Original
  clock : Original
  history : Original
  candidate : Original
  report : Original

def Documents.inputs (documents : Documents) : List Original :=
  [documents.request, documents.clock, documents.history, documents.candidate]

def Documents.pins (documents : Documents) : List String :=
  (documents.inputs ++ [documents.report]).map Original.measuredDigest

structure Limits where
  wire : Wire.Limits := {bytes := 4 * 1024 * 1024, depth := 32, nodes := 96000}
  inputBits : Nat := 4096
  resultBits : Nat := 262144

structure Scope where
  reach : String
  datum : String
  epoch : String
  deriving DecidableEq

structure Clock where
  scope : Scope
  start : ℚ
  finish : ℚ

structure Prepared where
  scope : Scope
  tolerance : ℚ
  schedule : Schedule

inductive Accuracy where
  | within | openBound
  deriving DecidableEq, Repr

structure Report where
  scope : Scope
  window : ℚ × ℚ
  rows : List StageRow
  terminal : ℚ
  terminalRange : Enclosure
  accumulated : Ledger
  tolerance : ℚ
  radius : ℚ
  accuracy : Accuracy
  deriving DecidableEq

private def require (condition : Prop) [Decidable condition] : Option Unit :=
  if condition then some () else none

private def label? : Value → Option String
  | .string name => do
    let first ← name.toList.head?
    let last ← name.toList.getLast?
    require (name.length ≤ 128 ∧ first.isWhitespace = false ∧ last.isWhitespace = false)
    return name
  | _ => none

private def exact (fields : List (String × Value)) (name expected : String) : Option Unit :=
  field? fields name >>= literal? expected

private def window? (bits : Nat) : Value → Option (ℚ × ℚ)
  | .array [first, last] => do
    let left ← rational? bits first
    let right ← rational? bits last
    require (left < right)
    return (left, right)
  | _ => none

private def band? (bits : Nat) (value : Value) : Option Band := do
  let row ← object? ["nominal", "lower", "upper"] value
  let nominal ← field? row "nominal" >>= rational? bits
  let lower ← field? row "lower" >>= rational? bits
  let upper ← field? row "upper" >>= rational? bits
  if covered : lower ≤ nominal ∧ nominal ≤ upper then
    some ⟨nominal, lower, upper, covered.1, covered.2⟩
  else none

private def inputPins := ["clock_sha256", "history_sha256", "candidate_sha256"]
private def scopeFields := ["reach_id", "vertical_datum", "time_epoch"]

private def bindPins (documents : Documents) (row : List (String × Value)) : Option Unit := do
  exact row "clock_sha256" documents.clock.measuredDigest
  exact row "history_sha256" documents.history.measuredDigest
  exact row "candidate_sha256" documents.candidate.measuredDigest

private def scope? (row : List (String × Value)) : Option Scope := do
  return ⟨← field? row "reach_id" >>= label?, ← field? row "vertical_datum" >>= label?,
    ← field? row "time_epoch" >>= label?⟩

private def request? (documents : Documents) (bits : Nat) (value : Value) : Option ℚ := do
  let row ← object? (["format", "maximum_relief_error_m"] ++ inputPins) value
  exact row "format" "scicert-river-r04-acceleration-request/1"
  bindPins documents row
  let limit ← field? row "maximum_relief_error_m" >>= rational? bits
  require (0 ≤ limit)
  return limit

private def clock? (bits : Nat) (value : Value) : Option Clock := do
  let row ← object? (["format", "window_s"] ++ scopeFields) value
  exact row "format" "scicert-river-r04-relief-clock/1"
  let (start, finish) ← field? row "window_s" >>= window? bits
  return ⟨← scope? row, start, finish⟩

private def history? (clock : String) (bits : Nat) (value : Value) : Option (Band × List Value) := do
  let row ← object? ["format", "clock_sha256", "opening_relief_m", "segments"] value
  exact row "format" "scicert-river-r04-forcing-history/1"
  exact row "clock_sha256" clock
  let .array stages ← field? row "segments" | none
  require (stages ≠ [])
  return (← field? row "opening_relief_m" >>= band? bits, stages)

private def candidate? (documents : Documents) (value : Value) : Option (List Value) := do
  let row ← object? ["format", "clock_sha256", "history_sha256", "segments"] value
  exact row "format" "scicert-river-r04-accelerated-trajectory/1"
  exact row "clock_sha256" documents.clock.measuredDigest
  exact row "history_sha256" documents.history.measuredDigest
  let .array stages ← field? row "segments" | none
  return stages

private def action? (bits : Nat) : Value → Option (Option Action)
  | .null => some none
  | value => do
    let row ← object? ["id", "at_s", "relief_jump_m"] value
    let id ← field? row "id" >>= label?
    let atTime ← field? row "at_s" >>= rational? bits
    let jump ← field? row "relief_jump_m" >>= band? bits
    return some ⟨id, atTime, jump⟩

private def optionalLabel? : Value → Option (Option String)
  | .null => some none
  | value => some <$> label? value

private def stage? (bits : Nat) (input output : Value) : Option Stage := do
  let plan ← object? ["window_s", "acceleration_factor", "uplift_m_s", "base_level_m_s",
    "incision_per_s", "solver_tolerance_m", "engineering"] input
  let observed ← object? ["window_s", "morphology_duration_s", "opening_relief_m",
    "pre_action_relief_m", "closing_relief_m", "engineering_id"] output
  let (left, right) ← field? plan "window_s" >>= window? bits
  let observedWindow ← field? observed "window_s" >>= window? bits
  require (observedWindow = (left, right))
  let factor ← field? plan "acceleration_factor" >>= rational? bits
  let morphology ← field? observed "morphology_duration_s" >>= rational? bits
  let opening ← field? observed "opening_relief_m" >>= rational? bits
  let pre ← field? observed "pre_action_relief_m" >>= rational? bits
  let closing ← field? observed "closing_relief_m" >>= rational? bits
  let uplift ← field? plan "uplift_m_s" >>= band? bits
  let base ← field? plan "base_level_m_s" >>= band? bits
  let incision ← field? plan "incision_per_s" >>= band? bits
  let tolerance ← field? plan "solver_tolerance_m" >>= rational? bits
  let action ← field? plan "engineering" >>= action? bits
  let event ← field? observed "engineering_id" >>= optionalLabel?
  require (event = action.map (·.id) ∧ 0 ≤ tolerance)
  if ordered : left < right then
    if accelerated : 1 ≤ factor then
      if morphologyExact : morphology = factor * (right - left) then
        if physicalIncision : 0 ≤ incision.lower then
          if actionAt : (action.map (·.atTime)).getD right = right then
            if actionExact : closing = pre + (action.map (·.jump.nominal)).getD 0 then
              return ⟨left, right, ordered, factor, accelerated, morphology, morphologyExact,
                opening, pre, closing, uplift, base, incision, physicalIncision, tolerance, action, by
                  intro item member
                  cases chosen : action with
                  | none => simp [chosen] at member
                  | some value =>
                    have same : value = item := by simpa [chosen] using member
                    simpa [chosen, ← same] using actionAt, actionExact⟩
            else none
          else none
        else none
      else none
    else none
  else none

def reopen (documents : Documents) (limits : Limits) : Option Prepared :=
  (require ((documents.inputs.map (·.bytes.length)).sum ≤ limits.wire.bytes)).bind fun _ =>
  (decodeBytes (request? documents limits.inputBits) documents.request.bytes limits.wire).bind fun tolerance =>
  (decodeBytes (clock? limits.inputBits) documents.clock.bytes limits.wire).bind fun clock =>
  (decodeBytes (history? documents.clock.measuredDigest limits.inputBits) documents.history.bytes limits.wire).bind fun history =>
  (decodeBytes (candidate? documents) documents.candidate.bytes limits.wire).bind fun candidate => do
    require (history.2.length = candidate.length)
    let stages ← (history.2.zip candidate).mapM fun (plan, observed) => stage? limits.inputBits plan observed
    let schedule ← Schedule.check clock.start clock.finish history.1 stages
    return ⟨clock.scope, tolerance, schedule⟩

def Prepared.result (prepared : Prepared) : Report :=
  let schedule := prepared.schedule
  let ledger := schedule.accumulated
  ⟨prepared.scope, (schedule.start, schedule.finish), schedule.rows, schedule.terminal,
    enclosure schedule.terminal ledger.radius, ledger, prepared.tolerance, ledger.radius,
    if ledger.radius ≤ prepared.tolerance then .within else .openBound⟩

private def range? (bits : Nat) : Value → Option Enclosure
  | .array [first, last] => do
    let lower ← rational? bits first
    let upper ← rational? bits last
    require (lower ≤ upper)
    return ⟨lower, upper⟩
  | _ => none

private def channelNames := ["solver", "time_step", "acceleration", "uplift", "base_level", "climate"]

private def channels? (bits : Nat) (row : List (String × Value)) : Option Channels := do
  let get (name : String) := field? row name >>= rational? bits
  return ⟨← get "solver", ← get "time_step", ← get "acceleration", ← get "uplift", ← get "base_level", ← get "climate"⟩

private def stageRow? (bits : Nat) (value : Value) : Option StageRow := do
  let row ← object? ["window_s", "engineering_id", "morphology_duration_s", "pre_action_relief_enclosure_m",
    "closing_relief_enclosure_m", "added_error_m"] value
  let (left, right) ← field? row "window_s" >>= window? bits
  let duration ← field? row "morphology_duration_s" >>= rational? bits
  let event ← field? row "engineering_id" >>= optionalLabel?
  let pre ← field? row "pre_action_relief_enclosure_m" >>= range? bits
  let closing ← field? row "closing_relief_enclosure_m" >>= range? bits
  let error ← field? row "added_error_m" >>= object? (channelNames ++ ["engineering"])
  return ⟨left, right, duration, event, pre, closing, ← channels? bits error,
    ← field? error "engineering" >>= rational? bits⟩

private def accuracy? : Value → Option Accuracy
  | .string "WITHIN_TOLERANCE" => some .within
  | .string "OPEN" => some .openBound
  | _ => none

private def report? (documents : Documents) (bits : Nat) (value : Value) : Option Report := do
  let openClaims := ["native_proof_established", "physical_model_applicability_established", "field_qualification_established"]
  let row ← object? (["format", "status", "request_sha256", "originals", "scope", "window_s", "stages",
    "terminal_candidate_relief_m", "terminal_relief_enclosure_m", "accumulated_error_m",
    "maximum_relief_error_m", "terminal_radius_m", "accuracy_status"] ++ openClaims) value
  exact row "format" "scicert-river-r04-physical-relief-enclosure/1"
  exact row "status" "CONDITIONAL_PHYSICAL_RELIEF_ENCLOSURE"
  exact row "request_sha256" documents.request.measuredDigest
  let pins ← field? row "originals" >>= object? inputPins
  bindPins documents pins
  require (openClaims.all (fun name => field? row name == some (.bool false)) = true)
  let scope ← field? row "scope" >>= object? scopeFields >>= scope?
  let window ← field? row "window_s" >>= window? bits
  let stages ← field? row "stages" >>= array? (stageRow? bits)
  let terminal ← field? row "terminal_candidate_relief_m" >>= rational? bits
  let terminalRange ← field? row "terminal_relief_enclosure_m" >>= range? bits
  let errors ← field? row "accumulated_error_m" >>= object? (["opening", "engineering"] ++ channelNames)
  let ledger := Ledger.mk (← field? errors "opening" >>= rational? bits) (← channels? bits errors)
    (← field? errors "engineering" >>= rational? bits)
  return ⟨scope, window, stages, terminal, terminalRange, ledger,
    ← field? row "maximum_relief_error_m" >>= rational? bits,
    ← field? row "terminal_radius_m" >>= rational? bits, ← field? row "accuracy_status" >>= accuracy?⟩

structure Checked (selected : List String) (documents : Documents) (limits : Limits) where
  prepared : Prepared
  report : Report
  originalsExact : documents.pins = selected
  inputsExact : reopen documents limits = some prepared
  reportExact : decodeBytes (report? documents limits.resultBits) documents.report.bytes limits.wire = some report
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
        match reportExact : decodeBytes (report? documents limits.resultBits) documents.report.bytes limits.wire with
        | none => .error .reportRejected
        | some report =>
          if calculationExact : prepared.result = report then
            .ok ⟨prepared, report, originals, inputExact, reportExact, calculationExact⟩
          else .error .calculationMismatch
    else .error .originalMismatch
  else .error .originalMismatch

theorem Checked.inputByteMeaning {selected documents limits} (checked : Checked selected documents limits) :
    ∀ original ∈ documents.inputs,
      ∃ value, Grammar.ByteDocument original.bytes value ∧ Grammar.Admissible limits.wire original.bytes value := by
  have accepted := checked.inputsExact
  simp only [reopen, Option.bind_eq_some_iff] at accepted
  obtain ⟨_, _, tolerance, requestExact, clock, clockExact, history, historyExact, candidate, candidateExact, _⟩ :=
    accepted
  obtain ⟨requestValue, requestBytes, requestLimits, _⟩ := decodeBytes_sound requestExact
  obtain ⟨clockValue, clockBytes, clockLimits, _⟩ := decodeBytes_sound clockExact
  obtain ⟨historyValue, historyBytes, historyLimits, _⟩ := decodeBytes_sound historyExact
  obtain ⟨candidateValue, candidateBytes, candidateLimits, _⟩ := decodeBytes_sound candidateExact
  intro original member
  simp only [Documents.inputs, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact ⟨requestValue, requestBytes, requestLimits⟩
  · exact ⟨clockValue, clockBytes, clockLimits⟩
  · exact ⟨historyValue, historyBytes, historyLimits⟩
  · exact ⟨candidateValue, candidateBytes, candidateLimits⟩

theorem Checked.reportByteMeaning {selected documents limits} (checked : Checked selected documents limits) :
    ∃ value, Grammar.ByteDocument documents.report.bytes value ∧ Grammar.Admissible limits.wire documents.report.bytes value ∧
      report? documents limits.resultBits value = some checked.report :=
  decodeBytes_sound checked.reportExact

/-- The intervals in the exact retained report enclose the corresponding realized physical states. -/
theorem Checked.encloses {selected documents limits} (checked : Checked selected documents limits)
    {physicalOpening physicalClosing : ℝ} {observations : List (ℝ × ℝ)}
    (admitted : checked.prepared.schedule.initial.Contains physicalOpening)
    (realized : checked.prepared.schedule.exactHistory.Realizes physicalOpening physicalClosing observations) :
    List.Forall₂ (fun row observed => row.preAction.Contains observed.1 ∧ row.closing.Contains observed.2)
      checked.report.rows observations ∧ checked.report.terminalRange.Contains physicalClosing := by
  rw [← checked.calculationExact]
  exact checked.prepared.schedule.encloses admitted realized

end GeoLean.RiverFormation.R04.ReliefOriginals

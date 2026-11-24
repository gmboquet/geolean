import GeoLean.Dynamics.RegisteredFEMReplay

/-! Check the published stage errors and readout bounds against the same
source-bound trajectory and registered continuum FEM forcing. -/
namespace GeoLean.Dynamics.RegisteredFEMPublication

open GeoLean.Wire GeoLean.Wire.Fields
open GeoLean.FEM
open GeoLean.FEM.AnisotropicSource (Packet)
open ForcedMultirateHistory FEMForcingTransfer

private abbrev Fields := List (String × Value)

private def expectRational (bits : Nat) (fields : Fields) (key : String) (expected : ℚ) :
    Option Unit := do
  guard ((← (field? fields key).bind (rational? bits)) = expected)

private def expectRationals (bits : Nat) (fields : Fields) (expected : List (String × ℚ)) :
    Option Unit := do
  let _ ← expected.mapM fun (key, number) => expectRational bits fields key number
  pure ()

private def checkStage (resultBits : Nat) (step : TraceStep) (value : Value) : Option Unit := do
  let numbers := [
    ("end_time", step.next.time), ("exchange_lag", step.forcing.lag),
    ("forcing_lower", step.forcing.lower), ("forcing_upper", step.forcing.upper),
    ("forcing_radius", step.forcing.radius), ("forcing_error", step.next.forcing),
    ("numerical_error", step.next.numerical), ("total_state_error", step.next.totalError)]
  let fields ← object? (numbers.map Prod.fst) value
  expectRationals resultBits fields numbers

private def checkChannel (resultBits : Nat) (bounds : OutputValue) (value : Value) : Option Unit := do
  let numbers := [("center", bounds.center), ("lower", bounds.lower),
    ("upper", bounds.upper), ("radius", bounds.radius)]
  let fields ← object? (numbers.map Prod.fst) value
  expectRationals resultBits fields numbers

private def checkRow (resultBits : Nat) (row : ℚ × OutputValue × OutputValue)
    (value : Value) : Option Unit := do
  let fields ← object? ["time", "values"] value
  let .array [first, second] ← field? fields "values" | none
  expectRational resultBits fields "time" row.1
  checkChannel resultBits row.2.1 first
  checkChannel resultBits row.2.2 second

private def checkTable {α : Type} (check : α → Value → Option Unit)
    (expected : List α) (publication : Value) : Option Unit := do
  let .array rows := publication | none
  guard (rows.length = expected.length)
  let _ ← (expected.zip rows).mapM fun (a, row) => check a row
  pure ()

private def unresolved (h : History) (result : Result) : List String :=
  let varied := result.rows.head?.any (fun (_, first, second) =>
    result.rows.any (fun (_, a, b) => decide (a.center ≠ first.center ∨ b.center ≠ second.center)))
  (if varied then [] else ["nonconstant_output"]) ++
  (if 0 < result.maxRadius then [] else ["nonvacuous_output_bounds"]) ++
  (if h.tolerance < result.maxRadius then ["useful_output_tolerance"] else [])

/-- Check the original report's custody links, every stage and readout row,
the complete terminal error split and the outward usefulness decision. -/
def checkPublished (resultBits : Nat) (history : Value) (h : History)
    (trace : List TraceStep) (result : Result) (publication : Value) : Option Unit := do
  let .object original := history | none
  let .object producer ← field? original "producer_output" | none
  let .object forcing ← field? original "forcing_enclosure" | none
  let .object fields := publication | none
  literal? "forced-two-component-affine-multirate-history/v1" (← field? fields "scheme")
  literal? "BOUND_VERIFIED" (← field? fields "dynamics_status")
  literal? (if result.useful h.tolerance then "BOUND_VERIFIED" else "OPEN") (← field? fields "status")
  literal? (if h.slowForcing then "slow" else "fast") (← field? fields "forcing_component")
  let .string sourceDigest ← field? producer "source_digest" | none
  literal? sourceDigest (← field? fields "source_digest")
  let .string historyDigest ← field? original "history_digest" | none
  literal? historyDigest (← field? fields "history_digest")
  let .string forcingDigest ← field? forcing "source_digest" | none
  literal? forcingDigest (← field? fields "forcing_source_digest")
  let reasons ← (field? fields "unresolved").bind (array? fun
    | .string reason => some reason
    | _ => none)
  guard (reasons = unresolved h result)
  expectRationals resultBits fields [
    ("final_time", result.final.time), ("growth_enclosure", result.final.growth),
    ("numerical_trajectory_error", result.final.numerical), ("forcing_error", result.final.forcing),
    ("total_trajectory_error", result.final.totalError),
    ("output_tolerance", h.tolerance), ("max_output_radius", result.maxRadius)]
  checkTable (checkStage resultBits) trace (← field? fields "stage_bounds")
  checkTable (checkRow resultBits) result.rows (← field? fields "output_bounds")

structure Replay where
  registration : Registration
  input : OriginalHistory
  trace : List TraceStep
  result : Result

def replay (bits resultBits : Nat) (registrationDigest affineDigest : String)
    (numerical registration affine history publication : Value)
    (packet : Packet) (claim : MixedSquareReplay.Claim) : Option Replay := do
  let reg ← decodeRegistration bits registration
  guard (reg.affineSourceSha256 = affineDigest)
  checkInputLinks registrationDigest numerical history
  checkOriginalAffineSource affine history
  let original ← decodeOriginalHistory bits resultBits history
  guard (TransferConditions reg packet original.history claim.lower claim.upper)
  let (trace, result) ← original.replayTrace
  checkPublished resultBits history original.history trace result publication
  pure ⟨reg, original, trace, result⟩

structure Checks (bits resultBits : Nat) (registrationDigest affineDigest : String)
    (numerical registration affine history publication : Value)
    (packet : Packet) (claim : MixedSquareReplay.Claim) (r : Replay) : Prop where
  registration : decodeRegistration bits registration = some r.registration
  affineDigest : r.registration.affineSourceSha256 = affineDigest
  links : checkInputLinks registrationDigest numerical history = some ()
  sameModel : checkOriginalAffineSource affine history = some ()
  original : decodeOriginalHistory bits resultBits history = some r.input
  transfer : TransferConditions r.registration packet r.input.history claim.lower claim.upper
  trace : r.input.replayTrace = some (r.trace, r.result)
  published : checkPublished resultBits history r.input.history r.trace r.result publication = some ()

theorem replay_sound {bits resultBits registrationDigest affineDigest numerical registration affine history
    publication packet claim r}
    (accepted : replay bits resultBits registrationDigest affineDigest
      numerical registration affine history publication packet claim = some r) :
    Checks bits resultBits registrationDigest affineDigest
      numerical registration affine history publication packet claim r := by
  unfold replay at accepted
  obtain ⟨reg, regAccepted, remaining⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨_, digestAccepted, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, links, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, sameModel, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨original, source, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, transferred, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨⟨trace, result⟩, traced, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, published, adopted⟩ := Option.bind_eq_some_iff.mp remaining
  have same : Replay.mk reg original trace result = r := Option.some.inj adopted
  subst r
  refine ⟨regAccepted, ?_, ?_, ?_, source, ?_, traced, ?_⟩
  · by_contra wrong
    simp [guard, wrong] at digestAccepted
  · simpa using links
  · simpa using sameModel
  · by_contra wrong
    simp [guard, wrong] at transferred
  · simpa using published

private theorem checkChain_original_stages {model degree slowForcing previous stages trace}
    (checked : checkChain model degree slowForcing previous stages = some trace) :
    trace.map (fun step => (step.stage, step.forcing)) = stages := by
  induction stages generalizing previous trace with
  | nil =>
    have empty : ([] : List TraceStep) = trace := by simpa only [checkChain, Option.some.injEq] using checked
    subst trace
    rfl
  | cons entry rest ih =>
    obtain ⟨stage, forcing⟩ := entry
    simp only [checkChain] at checked
    obtain ⟨next, _, continued⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨tail, replayed, retained⟩ := Option.bind_eq_some_iff.mp continued
    have exactTrace : ⟨previous, stage, forcing, next⟩ :: tail = trace := Option.some.inj retained
    subst trace
    exact congrArg (List.cons (stage, forcing)) (ih replayed)

/-- Recover every registered stage and forcing pair in order. The trajectory
includes the original initial point and ends at the last checked state. -/
theorem Checks.original_stage_roster {bits resultBits registrationDigest affineDigest numerical registration affine
    history publication packet claim r}
    (checked : Checks bits resultBits registrationDigest affineDigest
      numerical registration affine history publication packet claim r) :
    r.trace.map (fun step => (step.stage, step.forcing)) = r.input.history.stages ∧
      r.result.trajectory = (r.input.history.initial.time, r.input.history.initial.value) ::
        r.trace.map (fun step => (step.next.time, step.next.value)) ∧
      ∃ last, r.trace.getLast? = some last ∧ r.result.final = last.next := by
  obtain ⟨_, chain, last, observations, terminal, _, result⟩ :=
    History.trace_view (OriginalHistory.replayTrace_checked checked.trace)
  refine ⟨checkChain_original_stages chain, ?_, last, terminal, ?_⟩
  · rw [← result]
    rfl
  · rw [← result]
    rfl

/-- Bind the actual continuum QoI, every published output, and the disposition
to the six byte documents. The ODE and initial-state premises remain explicit. -/
def FromOriginal (bits resultBits : Nat) (registrationDigest affineDigest : String)
    (numericalBytes requestBytes registrationBytes affineBytes historyBytes publicationBytes : List UInt8)
    (claim : MixedSquareReplay.Claim) (useful : Bool) : Prop :=
  ∃ numerical request registration affine history publication packet r,
    Grammar.ByteDocument numericalBytes numerical ∧ Grammar.ByteDocument requestBytes request ∧
    Grammar.ByteDocument registrationBytes registration ∧ Grammar.ByteDocument affineBytes affine ∧
    Grammar.ByteDocument historyBytes history ∧ Grammar.ByteDocument publicationBytes publication ∧
    MixedSquareReplay.Checks bits numerical request packet claim ∧
    Checks bits resultBits registrationDigest affineDigest numerical registration affine history publication packet claim r ∧
    r.result.useful r.input.history.tolerance = useful ∧
    CoupledEnclosure r.registration packet r.input.history r.result

theorem original_publication {bits resultBits registrationDigest affineDigest numericalBytes requestBytes
    registrationBytes affineBytes historyBytes publicationBytes numerical request registration affine
    history publication packet claim r useful}
    (numericalSource : Grammar.ByteDocument numericalBytes numerical)
    (requestSource : Grammar.ByteDocument requestBytes request)
    (registrationSource : Grammar.ByteDocument registrationBytes registration)
    (affineSource : Grammar.ByteDocument affineBytes affine)
    (historySource : Grammar.ByteDocument historyBytes history)
    (publicationSource : Grammar.ByteDocument publicationBytes publication)
    (fem : MixedSquareReplay.Checks bits numerical request packet claim)
    (accepted : replay bits resultBits registrationDigest affineDigest
      numerical registration affine history publication packet claim = some r)
    (disposition : r.result.useful r.input.history.tolerance = useful) :
    FromOriginal bits resultBits registrationDigest affineDigest numericalBytes requestBytes
      registrationBytes affineBytes historyBytes publicationBytes claim useful := by
  have checked := replay_sound accepted
  have stableTrace := OriginalHistory.replayTrace_checked checked.trace
  have enclosed : r.input.history.checkEnclosure = some r.result := by
    simp only [History.checkEnclosure, stableTrace, Option.map_some]
  exact ⟨numerical, request, registration, affine, history, publication, packet, r, numericalSource,
    requestSource, registrationSource, affineSource, historySource, publicationSource, fem, checked,
    disposition, couple fem.enclosures.continuumOutput (History.checked_enclosure_sound enclosed) checked.transfer⟩

#print axioms replay_sound
#print axioms Checks.original_stage_roster
#print axioms original_publication

end GeoLean.Dynamics.RegisteredFEMPublication

import GeoLean.Dynamics.ProducerWitnessSource

/-! Original-byte arithmetic replay for the registered 32-stage affine Taylor reference.
This checks the finite rational series and its reported geometric tail and readouts.
The host supplies content identities. The real-flow approximation and the separate
producer, execution provenance and applicability obligations are outside this replay. -/
namespace GeoLean.Dynamics.RegisteredAffineReference

open GeoLean.Wire
open ProducerWitness
open ProducerWitnessSource (object? field? literal? array? rational? rationals?
  naturalLiteral? rationalLiteral? decodeModels decodeInitialState decodeObservation
  decodeExecution decodeNotEstablished)

private def caseId := "e2e-geoscience/v1"
private def implementation := "augmented-affine-matrix-exponential-rational-taylor/v1"
private def seriesDegree : Nat := 32
private def finalTime : ℚ := 3 / 4
private def observationTimes : List ℚ := [0, 1 / 8, 3 / 8, finalTime]

private def macroTimes : List ℚ :=
  (List.range 33).map fun index => (index : ℚ) * (3 / 128)

/-- The only off-grid readout is between macro indices five and six. -/
private def referenceTimes : List ℚ := macroTimes.take 6 ++ [1 / 8] ++ macroTimes.drop 6

structure Pins where
  source : String
  referenceModel : String
  referenceStates : List String

structure State where
  time : ℚ
  slow : ℚ
  fast : ℚ
  tail : ℚ
  deriving DecidableEq

def exactState (fastOffset time : ℚ) : State :=
  let (slow, fast) := referenceState fastOffset seriesDegree time 0 0
  ⟨time, slow, fast, referenceTail fastOffset seriesDegree time 0 0⟩

private def decodeDomain (value : Value) : Option Unit := do
  let fields ← object? ["slow", "fast"] value
  let interval (value : Value) : Option Unit := do
    let bounds ← object? ["lower", "upper"] value
    rationalLiteral? (-4) (← field? bounds "lower")
    rationalLiteral? 4 (← field? bounds "upper")
  interval (← field? fields "slow")
  interval (← field? fields "fast")

private def decodeGronwall (value : Value) : Option Unit := do
  let fields ← object? ["series_degree", "growth_bound", "accuracy_bound"] value
  naturalLiteral? 32 (← field? fields "series_degree")
  rationalLiteral? 100 (← field? fields "growth_bound")
  rationalLiteral? 100 (← field? fields "accuracy_bound")

def decodeSource (value : Value) : Option ℚ := do
  let fields ← object? ["format", "case_id", "model", "initial_time", "initial_state",
    "final_time", "macro_steps", "micro_steps", "observation_times", "observation",
    "domain", "gronwall", "reference_series_degree"] value
  literal? "scicert-e2e-affine-source/0.1" (← field? fields "format")
  literal? caseId (← field? fields "case_id")
  let fastOffset ← decodeModels (← field? fields "model")
  rationalLiteral? 0 (← field? fields "initial_time")
  decodeInitialState (← field? fields "initial_state")
  rationalLiteral? finalTime (← field? fields "final_time")
  naturalLiteral? 32 (← field? fields "macro_steps")
  naturalLiteral? 4 (← field? fields "micro_steps")
  rationals? observationTimes (← field? fields "observation_times")
  decodeObservation (← field? fields "observation")
  decodeDomain (← field? fields "domain")
  decodeGronwall (← field? fields "gronwall")
  naturalLiteral? seriesDegree (← field? fields "reference_series_degree")
  some fastOffset

private def decodeState (pin : String) (value : Value) : Option State := do
  let fields ← object? ["time", "state", "truncation_bound", "state_digest"] value
  literal? pin (← field? fields "state_digest")
  let time ← rational? (← field? fields "time")
  let [slow, fast] ← array? rational? (← field? fields "state") | none
  let [tail, duplicate] ← array? rational? (← field? fields "truncation_bound") | none
  if duplicate = tail then some ⟨time, slow, fast, tail⟩ else none

private def decodeStates : List String → List Value → Option (List State)
  | [], [] => some []
  | pin :: pins, entry :: rest => do
    let head ← decodeState pin entry
    let tail ← decodeStates pins rest
    some (head :: tail)
  | _, _ => none

private def decodeWitness (pins : Pins) (value : Value) : Option (List State) := do
  let fields ← object? ["format", "source_digest", "model_digest", "series_degree",
    "initial_time", "initial_state", "states"] value
  literal? "scicert-e2e-affine-reference-witness/0.1" (← field? fields "format")
  literal? pins.source (← field? fields "source_digest")
  literal? pins.referenceModel (← field? fields "model_digest")
  naturalLiteral? seriesDegree (← field? fields "series_degree")
  rationalLiteral? 0 (← field? fields "initial_time")
  decodeInitialState (← field? fields "initial_state")
  let .array states ← field? fields "states" | none
  decodeStates pins.referenceStates states

private def decodePoint (valuesField : String) (value : Value) : Option (ℚ × ℚ × ℚ) := do
  let fields ← object? ["time", valuesField] value
  let time ← rational? (← field? fields "time")
  let [first, second] ← array? rational? (← field? fields valuesField) | none
  some (time, first, second)

private def localStates (states : List State) (times : List ℚ) : Option (List State) :=
  times.mapM fun time => states.find? (fun row => row.time == time)

private def statePoint (state : State) : ℚ × ℚ × ℚ :=
  (state.time, state.slow, state.fast)

private def observedPoint (state : State) : ℚ × ℚ × ℚ :=
  (state.time, observeSlow state.slow state.fast, observeFast state.slow state.fast)

private def decodeVerification (states : List State) (value : Value) : Option Unit := do
  let fields ← object? ["status", "scheme", "max_truncation_error"] value
  literal? "BOUND_VERIFIED" (← field? fields "status")
  literal? implementation (← field? fields "scheme")
  rationalLiteral? (states.foldl (fun bound row => max bound row.tail) 0)
    (← field? fields "max_truncation_error")

def decodeReference (pins : Pins) (value : Value) : Option (List State) := do
  let fields ← object? ["format", "case_id", "source_digest", "implementation", "execution",
    "raw_observations", "candidate_field", "trajectory", "reference_witness", "verification",
    "not_established"] value
  literal? "scicert-e2e-reference-output/0.1" (← field? fields "format")
  literal? caseId (← field? fields "case_id")
  literal? pins.source (← field? fields "source_digest")
  literal? implementation (← field? fields "implementation")
  decodeExecution (← field? fields "execution")
  decodeNotEstablished (← field? fields "not_established")
  let states ← decodeWitness pins (← field? fields "reference_witness")
  let readouts ← localStates states observationTimes
  let macroStates ← localStates states macroTimes
  let candidate ← array? (decodePoint "state") (← field? fields "candidate_field")
  let trajectory ← array? (decodePoint "state") (← field? fields "trajectory")
  let observations ← array? (decodePoint "values") (← field? fields "raw_observations")
  if candidate ≠ readouts.map statePoint then none
  if trajectory ≠ macroStates.map statePoint then none
  if observations ≠ readouts.map observedPoint then none
  decodeVerification states (← field? fields "verification")
  some states

structure Checked where
  fastOffset : ℚ
  states : List State
  exact : states = referenceTimes.map (exactState fastOffset)
  tailRatios : ∀ time ∈ referenceTimes, referenceRatio fastOffset seriesDegree time < 1

private def checkStates (fastOffset : ℚ) (states : List State) : Option Checked :=
  if exact : states = referenceTimes.map (exactState fastOffset) then
    if ratios : ∀ time ∈ referenceTimes, referenceRatio fastOffset seriesDegree time < 1 then
      some ⟨fastOffset, states, exact, ratios⟩
    else none
  else none

/-- Replay a source/reference pair after the caller has established its JSON grammar. -/
def replayValues (pins : Pins) (source reference : Value) : Option Checked := do
  let fastOffset ← decodeSource source
  let states ← decodeReference pins reference
  checkStates fastOffset states

def replay (limits : Limits) (pins : Pins) (source reference : List UInt8) : Option Checked := do
  let fastOffset ← Fields.decodeBytes decodeSource source limits
  let states ← Fields.decodeBytes (decodeReference pins) reference limits
  checkStates fastOffset states

def FromOriginal (pins : Pins) (source reference : List UInt8) (checked : Checked) : Prop :=
  ∃ sourceValue referenceValue,
    Grammar.ByteDocument source sourceValue ∧ Grammar.ByteDocument reference referenceValue ∧
      replayValues pins sourceValue referenceValue = some checked

theorem checked_original {pins : Pins} {source reference : List UInt8}
    {sourceValue referenceValue : Value} {checked : Checked}
    (sourceDocument : Grammar.ByteDocument source sourceValue)
    (referenceDocument : Grammar.ByteDocument reference referenceValue)
    (accepted : replayValues pins sourceValue referenceValue = some checked) :
    FromOriginal pins source reference checked :=
  ⟨sourceValue, referenceValue, sourceDocument, referenceDocument, accepted⟩

theorem Checked.state_computed (checked : Checked) {state : State}
    (member : state ∈ checked.states) :
    state = exactState checked.fastOffset state.time ∧
      referenceRatio checked.fastOffset seriesDegree state.time < 1 := by
  rw [checked.exact] at member
  obtain ⟨time, timeMem, same⟩ := List.mem_map.mp member
  subst state
  exact ⟨rfl, checked.tailRatios time timeMem⟩

theorem replay_admits_originals {limits : Limits} {pins : Pins} {source reference : List UInt8}
    {checked : Checked} (accepted : replay limits pins source reference = some checked) :
    (∃ value, Grammar.ByteDocument source value ∧ Grammar.Admissible limits source value) ∧
      (∃ value, Grammar.ByteDocument reference value ∧ Grammar.Admissible limits reference value) := by
  unfold replay at accepted
  cases sourceResult : Fields.decodeBytes decodeSource source limits with
  | none => simp [sourceResult] at accepted
  | some offset =>
    cases referenceResult : Fields.decodeBytes (decodeReference pins) reference limits with
    | none => simp [sourceResult, referenceResult] at accepted
    | some states =>
      obtain ⟨s, sourceDocument, sourceLimit, _⟩ := Fields.decodeBytes_sound sourceResult
      obtain ⟨r, referenceDocument, referenceLimit, _⟩ := Fields.decodeBytes_sound referenceResult
      exact ⟨⟨s, sourceDocument, sourceLimit⟩, ⟨r, referenceDocument, referenceLimit⟩⟩

#print axioms checked_original
#print axioms Checked.state_computed
#print axioms replay_admits_originals

end GeoLean.Dynamics.RegisteredAffineReference

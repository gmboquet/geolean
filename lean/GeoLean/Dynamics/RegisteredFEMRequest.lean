import GeoLean.Dynamics.RegisteredFEMPublication
import GeoLean.Dynamics.FEMReservoirSampling

/-! Bind a checked coupled publication to its independently selected proof
request and to the separate source and execution protocol originals. -/
namespace GeoLean.Dynamics.RegisteredFEMRequest

open GeoLean.Wire GeoLean.Wire.Fields
open ForcedMultirateHistory RegisteredFEMPublication

/-- The host independently measures the original document digests. The
request and the protocol rosters must refer to those same originals. -/
structure Pins where
  source : String
  execution : String
  registration : String
  affine : String

structure OriginalSelection where
  source : List UInt8
  execution : List UInt8
  proofRequest : List UInt8

structure Schedule where
  start : ℚ
  finish : ℚ
  initial : Point
  deriving DecidableEq

structure Requested where
  start : ℚ
  finish : ℚ
  macroSteps : Nat
  microSteps : Nat
  readoutTimes : List ℚ
  tolerance : ℚ
  slowForcing : Bool
  gain : ℚ
  offset : ℚ
  samplingScale : ℚ

private def matchAffineRoster (digest : String) (protocol : List (String × Value)) :
    Option Unit := do
  let .array inputs ← field? protocol "inputs" | none
  let [.object selected] := inputs.filter (fun entry =>
    match entry with
    | .object fields => ((field? fields "id").bind (literal? "affine-source")).isSome
    | _ => false) | none
  literal? "controlled_affine_model_source" (← field? selected "role")
  literal? digest (← field? selected "sha256")

def readProtocol (bits : Nat) (pins : Pins) (value : Value) : Option Schedule := do
  let .object protocol := value | none
  literal? "scicert-e2e-geoscience-protocol/0.1" (← field? protocol "format")
  literal? "e2e-geoscience/v1" (← field? protocol "case_id")
  FEMReservoirSampling.checkRegistrationRoster pins.registration value
  matchAffineRoster pins.affine protocol
  let .object model ← field? protocol "model" | none
  let .object reservoirs ← field? model "reservoirs" | none
  let .array [slow, fast] ← field? reservoirs "states" | none
  literal? "reservoir_slow" slow
  literal? "reservoir_fast" fast
  let [start, finish] ← (field? reservoirs "horizon").bind (array? (rational? bits)) | none
  let initial ← (field? reservoirs "initial_state").bind
    (object? ["reservoir_slow", "reservoir_fast"])
  let slow ← (field? initial "reservoir_slow").bind (rational? bits)
  let fast ← (field? initial "reservoir_fast").bind (rational? bits)
  return ⟨start, finish, ⟨slow, fast⟩⟩

private def matchPin (expected : String) (value : Value) : Option Unit := do
  let .object entry := value | none
  literal? expected (← field? entry "sha256")

def readRequest (bits : Nat) (pins : Pins) (value : Value) : Option Requested := do
  let .object request := value | none
  literal? "scicert-formal-proof-request/1" (← field? request "format")
  literal? "PROOF-REQUEST-E2E-COUPLED-DYNAMICS" (← field? request "task_id")
  literal? "GL-E2E-COUPLED-DYNAMICS-HANDOFF" (← field? request "requested_handoff")
  let .object protocol ← field? request "protocol" | none
  matchPin pins.source (← field? protocol "source_registration")
  matchPin pins.execution (← field? protocol "selected_execution_protocol")
  matchPin pins.registration (← field? protocol "forcing_registration")
  matchPin pins.affine (← field? protocol "affine_model")
  let .object scenario ← field? request "case" | none
  literal? "e2e-geoscience/v1" (← field? scenario "case_id")
  let [start, finish] ← (field? scenario "time").bind (array? (rational? bits)) | none
  let macroSteps ← (field? scenario "macro_steps").bind (natural? 64)
  let microSteps ← (field? scenario "micro_steps_per_macro").bind (natural? 64)
  let times ← (field? scenario "observation_times").bind (array? (rational? bits))
  let tolerance ← (field? scenario "output_tolerance").bind (rational? bits)
  let forcing ← (field? scenario "forcing").bind (object? ["kind", "component", "gain", "offset"])
  literal? "static-affine-qoi-to-additive-derivative/v1" (← field? forcing "kind")
  let .string component ← field? forcing "component" | none
  guard (component = "slow" ∨ component = "fast")
  let gain ← (field? forcing "gain").bind (rational? bits)
  let offset ← (field? forcing "offset").bind (rational? bits)
  let sampling ← (field? scenario "reservoir_sampling").bind (object? ["kind", "scale"])
  literal? "scaled-centered-fem-forcing-to-reservoir/v1" (← field? sampling "kind")
  let scale ← (field? sampling "scale").bind (rational? bits)
  return ⟨start, finish, macroSteps, microSteps, times, tolerance, component == "slow", gain, offset, scale⟩

/-- Each requested count, time, initial state and forcing parameter
corresponds to the same trajectory admitted by the previous proof. -/
def Matches (schedule : Schedule) (request : Requested) (r : Replay) : Prop :=
  schedule.start = request.start ∧ schedule.finish = request.finish ∧
  r.input.history.initial.time = schedule.start ∧ r.result.final.time = schedule.finish ∧
  r.input.history.initial.value = schedule.initial ∧
  r.input.history.stages.map (fun entry => entry.1.ratio) =
    List.replicate request.macroSteps request.microSteps ∧
  r.input.history.times = request.readoutTimes ∧ r.result.rows.map Prod.fst = request.readoutTimes ∧
  r.input.history.tolerance = request.tolerance ∧ r.registration.tolerance = request.tolerance ∧
  r.registration.slowForcing = request.slowForcing ∧ r.registration.gain = request.gain ∧
  r.registration.offset = request.offset ∧ r.registration.samplingScale = request.samplingScale

instance (schedule : Schedule) (request : Requested) (r : Replay) :
    Decidable (Matches schedule request r) := by
  unfold Matches
  infer_instance

def check (limits : Limits) (bits : Nat) (pins : Pins) (raw : OriginalSelection) (r : Replay) :
    Option Unit := do
  let expected ← decodeBytes (readProtocol bits pins) raw.source limits
  let selected ← decodeBytes (readProtocol bits pins) raw.execution limits
  guard (expected = selected)
  let request ← decodeBytes (readRequest bits pins) raw.proofRequest limits
  guard (Matches selected request r)

def BoundInputs (limits : Limits) (bits : Nat) (pins : Pins) (raw : OriginalSelection) (r : Replay) : Prop :=
  ∃ source execution proofRequest schedule request,
    Grammar.ByteDocument raw.source source ∧ Grammar.ByteDocument raw.execution execution ∧
    Grammar.ByteDocument raw.proofRequest proofRequest ∧
    Grammar.Admissible limits raw.source source ∧ Grammar.Admissible limits raw.execution execution ∧
    Grammar.Admissible limits raw.proofRequest proofRequest ∧
    readProtocol bits pins source = some schedule ∧ readProtocol bits pins execution = some schedule ∧
    readRequest bits pins proofRequest = some request ∧ Matches schedule request r

theorem check_sound {limits bits pins raw r} (accepted : check limits bits pins raw r = some ()) :
    BoundInputs limits bits pins raw r := by
  unfold check at accepted
  obtain ⟨expected, sourceRead, remaining⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨selected, executionRead, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, equal, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨request, requestRead, matched⟩ := Option.bind_eq_some_iff.mp remaining
  have same : expected = selected := by
    by_contra wrong
    simp [guard, wrong] at equal
  subst expected
  obtain ⟨source, sourceBytes, sourceLimits, sourceValue⟩ := decodeBytes_sound sourceRead
  obtain ⟨execution, executionBytes, executionLimits, executionValue⟩ := decodeBytes_sound executionRead
  obtain ⟨proofRequest, requestBytes, requestLimits, requestValue⟩ := decodeBytes_sound requestRead
  refine ⟨source, execution, proofRequest, selected, request, sourceBytes, executionBytes,
    requestBytes, sourceLimits, executionLimits, requestLimits, sourceValue, executionValue,
    requestValue, ?_⟩
  by_contra wrong
  simp [guard, wrong] at matched

/-- Keep the original six-document publication proof and the admitted
trajectory together with the independent request and separate protocols. -/
theorem original_requested_publication {limits bits resultBits pins raw numericalBytes requestBytes
    registrationBytes affineBytes historyBytes publicationBytes numerical request registration affine
    history publication packet claim r}
    (numericalSource : Grammar.ByteDocument numericalBytes numerical)
    (requestSource : Grammar.ByteDocument requestBytes request)
    (registrationSource : Grammar.ByteDocument registrationBytes registration)
    (affineSource : Grammar.ByteDocument affineBytes affine)
    (historySource : Grammar.ByteDocument historyBytes history)
    (publicationSource : Grammar.ByteDocument publicationBytes publication)
    (fem : GeoLean.FEM.MixedSquareReplay.Checks bits numerical request packet claim)
    (accepted : replay bits resultBits pins.registration pins.affine
      numerical registration affine history publication packet claim = some r)
    (disposition : r.result.useful r.input.history.tolerance = true)
    (selected : check limits bits pins raw r = some ()) :
    BoundInputs limits bits pins raw r ∧
      Checks bits resultBits pins.registration pins.affine numerical registration affine
        history publication packet claim r ∧
      FromOriginal bits resultBits pins.registration pins.affine numericalBytes requestBytes registrationBytes
        affineBytes historyBytes publicationBytes claim true :=
  ⟨check_sound selected, replay_sound accepted,
    original_publication numericalSource requestSource registrationSource affineSource historySource
      publicationSource fem accepted disposition⟩

#print axioms check_sound
#print axioms original_requested_publication

end GeoLean.Dynamics.RegisteredFEMRequest

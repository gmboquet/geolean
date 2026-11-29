import GeoLean.Dynamics.ForcedMultirateContinuous
import GeoLean.Proof.ControlledStudyOriginals
import GeoLean.Wire.CanonicalEncoding

/-! Verify the affine schedule in the original scientific-chain physics document. -/
namespace GeoLean.Dynamics.ScientificChainAffineSchedule

open GeoLean.Dynamics.ForcedMultirateHistory
open GeoLean.Proof.ControlledStudyOriginals (Hasher)
open GeoLean.Wire GeoLean.Wire.Fields

abbrev Fields := List (String × Value)

private def wireDigest? (hash : Hasher) (limits : Limits) (value : Value) : Option String := do
  let encoded ← (Canonical.canonicalEncode value limits).toOption
  let digest := hash ("scicert-core/0.2".toUTF8.data.toList ++ [0] ++ encoded)
  guard (Graph.digestSyntax digest)
  return digest

private def ratField (bits : Nat) (fields : Fields) (name : String) : Option ℚ :=
  (field? fields name).bind (rational? bits)

private def interval? (bits : Nat) (value : Value) : Option (ℚ × ℚ) := do
  let fields ← object? ["lower", "upper"] value
  let lower ← ratField bits fields "lower"
  let upper ← ratField bits fields "upper"
  guard (lower ≤ upper)
  return (lower, upper)

private def rate? (bits : Nat) (value : Value) : Option Rate := do
  let fields ← object? ["self_rate", "other_rate", "offset"] value
  return ⟨← ratField bits fields "self_rate", ← ratField bits fields "other_rate", ← ratField bits fields "offset"⟩

private def stage? (hash : Hasher) (limits : Limits) (bits : Nat) (modelDigest : String)
    (value : Value) : Option Stage := do
  let stateKeys := ["start", "end", "micro_steps", "slow_state", "fast_states"]
  let stageKeys := stateKeys ++ ["defect_bound", "roundoff_bound"]
  let fields ← object? (stageKeys ++ ["stage_digest", "state_digest"]) value
  let declaredStage ← field? fields "stage_digest"
  let declaredState ← field? fields "state_digest"
  let measuredStage ← wireDigest? hash limits (.object [
    ("format", .string "scicert-multirate-stage/0.1"), ("model_digest", .string modelDigest),
    ("stage", .object (fields.filter (fun col => stageKeys.contains col.1)))])
  let measuredState ← wireDigest? hash limits (.object (
    ("format", .string "scicert-multirate-state/0.1") :: fields.filter (fun col => stateKeys.contains col.1)))
  literal? measuredStage declaredStage
  literal? measuredState declaredState
  return ⟨← ratField bits fields "start", ← ratField bits fields "end",
    ← natural? 64 (← field? fields "micro_steps"), ← ratField bits fields "slow_state",
    ← array? (rational? bits) (← field? fields "fast_states"), ← ratField bits fields "defect_bound",
    ← ratField bits fields "roundoff_bound"⟩

private def event? (bits : Nat) (value : Value) : Option (ℚ × ℚ) := do
  let fields ← object? ["start", "end", "witness_digest"] value
  let .string witness ← field? fields "witness_digest" | none
  guard (Graph.digestSyntax witness)
  let start ← ratField bits fields "start"
  let finish ← ratField bits fields "end"
  guard (start ≤ finish)
  return (start, finish)

structure Original where
  model : Model
  degree : Nat
  initial : State
  stages : List Stage
  events : List (ℚ × ℚ)
  growthLimit : ℚ
  accuracyLimit : ℚ

def decodeOriginal (hash : Hasher) (limits : Limits) (bits : Nat) (value : Value) : Option Original := do
  let fields ← object? ["format", "scheme", "model_digest", "models", "domain", "initial_time",
    "initial_slow", "initial_fast", "initial_error", "stages", "events", "gronwall"] value
  literal? "scicert-multirate-coupling/0.1" (← field? fields "format")
  let scheme ← field? fields "scheme"
  literal? "frozen-slow-fast-micro-slow-macro/v1" scheme
  let rawModels ← field? fields "models"
  let modelDigest ← wireDigest? hash limits (.object [
    ("format", .string "scicert-multirate-model/0.1"), ("scheme", scheme), ("models", rawModels)])
  literal? modelDigest (← field? fields "model_digest")
  let models ← object? ["slow", "fast"] rawModels
  let domain ← object? ["slow", "fast"] (← field? fields "domain")
  let slow ← rate? bits (← field? models "slow")
  let fast ← rate? bits (← field? models "fast")
  let (slowLower, slowUpper) ← interval? bits (← field? domain "slow")
  let (fastLower, fastUpper) ← interval? bits (← field? domain "fast")
  let time ← ratField bits fields "initial_time"
  let slow0 ← ratField bits fields "initial_slow"
  let fast0 ← ratField bits fields "initial_fast"
  let error0 ← ratField bits fields "initial_error"
  guard (slowLower ≤ slow0 ∧ slow0 ≤ slowUpper ∧ fastLower ≤ fast0 ∧ fast0 ≤ fastUpper ∧ 0 ≤ error0)
  let gronwall ← object? ["series_degree", "growth_bound", "accuracy_bound"] (← field? fields "gronwall")
  let degree ← natural? 256 (← field? gronwall "series_degree")
  let growth ← ratField bits gronwall "growth_bound"
  let accuracy ← ratField bits gronwall "accuracy_bound"
  guard (0 ≤ growth ∧ 0 ≤ accuracy)
  let .array rawStages ← field? fields "stages" | none
  guard (0 < rawStages.length ∧ rawStages.length ≤ 512)
  let stages ← rawStages.mapM (stage? hash limits bits modelDigest)
  let events ← array? (event? bits) (← field? fields "events")
  return ⟨⟨slow, fast, ⟨⟨slowLower, fastLower⟩, ⟨slowUpper, fastUpper⟩⟩⟩,
    degree, ⟨time, ⟨slow0, fast0⟩, 1, error0, 0⟩, stages, events, growth, accuracy⟩

def Original.entries (source : Original) : List (Stage × Forcing) :=
  source.stages.map fun stage =>
    (stage, ⟨stage.finish - stage.start, source.model.slow.offset, source.model.slow.offset⟩)

structure Checked (hash : Hasher) (limits : Limits) (bits : Nat) (raw : List UInt8) where
  source : Original
  decoded : decodeBytes (decodeOriginal hash limits bits) raw limits = some source
  trace : List TraceStep
  checked : checkChain source.model source.degree true source.initial source.entries = some trace
  last : TraceStep
  terminal : trace.getLast? = some last
  growth : last.next.growth ≤ source.growthLimit
  events : source.events.all (fun (begin, endTime) =>
    decide (source.initial.time ≤ begin ∧ endTime ≤ last.next.time)) = true

def check (hash : Hasher) (limits : Limits) (bits : Nat) (raw : List UInt8) :
    Option (Checked hash limits bits raw) := do
  let ⟨source, decoded⟩ ← (decodeBytes (decodeOriginal hash limits bits) raw limits).attach
  let ⟨trace, checked⟩ ← (checkChain source.model source.degree true source.initial source.entries).attach
  let ⟨last, terminal⟩ ← trace.getLast?.attach
  if growth : last.next.growth ≤ source.growthLimit then
    if events : source.events.all (fun (begin, endTime) =>
        decide (source.initial.time ≤ begin ∧ endTime ≤ last.next.time)) = true then
      some ⟨source, decoded, trace, checked, last, terminal, growth, events⟩
    else none
  else none

def Checked.accuracyMet {hash limits bits raw} (result : Checked hash limits bits raw) : Bool :=
  decide (result.last.next.totalError ≤ result.source.accuracyLimit)

theorem Checked.original_meaning {hash limits bits raw} (result : Checked hash limits bits raw) :
    ∃ value, Grammar.ByteDocument raw value ∧ Grammar.Admissible limits raw value ∧
      decodeOriginal hash limits bits value = some result.source :=
  decodeBytes_sound result.decoded

/-- Every selected stage radius is valid throughout its original microsegments
    under the input affine differential equation and initial-error premise. -/
theorem Checked.encloses {hash limits bits raw} (result : Checked hash limits bits raw)
    (solution : ℝ → RealPoint) (forcing : ℝ → ℝ)
    (laws : ∀ entry ∈ result.source.entries,
      FollowsStage result.source.model true entry.1 entry.2 solution forcing)
    (initial : dist result.source.initial.value.real (solution (result.source.initial.time : ℝ)) ≤
      (result.source.initial.totalError : ℝ)) :
    ∀ entry ∈ result.trace, entry.Encloses solution :=
  checkChain_encloses result.checked laws initial

#print axioms Checked.original_meaning
#print axioms Checked.encloses

end GeoLean.Dynamics.ScientificChainAffineSchedule

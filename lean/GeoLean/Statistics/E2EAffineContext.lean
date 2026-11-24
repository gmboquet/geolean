import GeoLean.Statistics.E2EAffineLikelihood
import GeoLean.Statistics.E2EObservationReplay
import GeoLean.Wire.Scientific.Scalars

/-! The original affine scientific target and its normalized observation
roster share the frozen source and dimensionless model clock. -/
namespace GeoLean.Statistics.E2EAffineContext

open GeoLean.Wire GeoLean.Wire.Fields
open GeoLean.Scientific (Dimension decodeDimension dimensionless)
open GeoLean.General.TemporalTargetSource (digest?)
open E2EAffineLikelihood (AffineReading readAffineRoster)

structure Pins where
  protocol : String
  affine : String
  readouts : String
  model : String
  target : String
  support : String

structure Schedule where
  lower : ℚ
  upper : ℚ
  times : List ℚ
  deriving DecidableEq

structure Observation where
  support : String
  partition : String
  time : ℚ
  first : ℚ
  second : ℚ

def Observation.channels (row : Observation) : List (String × ℚ × ℕ × ℚ) :=
  [(row.partition, row.time, 0, row.first), (row.partition, row.time, 1, row.second)]

def readingProjection (row : AffineReading) : String × ℚ × ℕ × ℚ :=
  (row.partition, row.time, row.channel, row.readout)

structure Replay where
  schedule : Schedule
  unit : Dimension
  observations : List Observation
  readouts : List AffineReading
  unit_exact : unit = dimensionless
  times_exact : observations.map Observation.time = schedule.times
  channels_exact : List.Perm (observations.flatMap Observation.channels) (readouts.map readingProjection)
  within : ∀ time ∈ schedule.times, schedule.lower ≤ time ∧ time ≤ schedule.upper

private def readSchedule (bits : Nat) (affine : Value) : Option Schedule := do
  let .object fields := affine | none
  literal? "scicert-e2e-affine-source/0.1" (← field? fields "format")
  literal? "e2e-geoscience/v1" (← field? fields "case_id")
  return ⟨← rational? bits (← field? fields "initial_time"),
    ← rational? bits (← field? fields "final_time"),
    ← array? (rational? bits) (← field? fields "observation_times")⟩

private def readUnit (pins : Pins) (target : Value) : Option Dimension := do
  let fields ← object? ["candidate_independent", "declaration_source", "existence_obligation",
    "identity", "mode", "model", "output_unit"] target
  literal? pins.target (← field? fields "identity")
  literal? pins.model (← field? fields "model")
  let _ ← digest? (← field? fields "declaration_source")
  literal? "set-valued" (← field? fields "mode")
  literal? "obligation:e2e-affine-existence" (← field? fields "existence_obligation")
  let .bool true ← field? fields "candidate_independent" | none
  decodeDimension (← field? fields "output_unit")

private def readObservation (bits : Nat) (value : Value) : Option Observation := do
  let fields ← object? ["support_identity", "partition", "time", "values"] value
  let support ← digest? (← field? fields "support_identity")
  let .string partition ← field? fields "partition" | none
  let time ← rational? bits (← field? fields "time")
  let [first, second] ← array? (rational? bits) (← field? fields "values") | none
  return ⟨support, partition, time, first, second⟩

private def readSupport (bits : Nat) (pins : Pins) (schedule : Schedule) (value : Value) :
    Option (List Observation) := do
  let fields ← object? ["format", "horizon", "identity", "nonconstant", "observations",
    "physical_time_calibration_established", "source_digest", "target_identity", "time_unit", "times"] value
  literal? "scicert-e2e-observation-support/0.1" (← field? fields "format")
  literal? pins.support (← field? fields "identity")
  literal? pins.target (← field? fields "target_identity")
  literal? pins.model (← field? fields "source_digest")
  literal? "dimensionless_model_time" (← field? fields "time_unit")
  let .bool false ← field? fields "physical_time_calibration_established" | none
  let .bool true ← field? fields "nonconstant" | none
  let horizon ← object? ["lower", "upper"] (← field? fields "horizon")
  let lower ← rational? bits (← field? horizon "lower")
  let upper ← rational? bits (← field? horizon "upper")
  let times ← array? (rational? bits) (← field? fields "times")
  guard (lower = schedule.lower ∧ upper = schedule.upper ∧ times = schedule.times)
  let observations ← array? (readObservation bits) (← field? fields "observations")
  guard ((observations.map Observation.support).Nodup ∧
    1 < (observations.map fun row => (row.first, row.second)).eraseDups.length)
  return observations

/-- The verifier supplies the selected identities and measured byte digests.
The checker keeps only the exact normalized target and model-time support. -/
def replay (bits : Nat) (pins : Pins) (protocol context affine : Value)
    (affineBytes readoutBytes : List UInt8) : Option Replay := do
  E2EObservationReplay.checkAffineContextSources pins.protocol pins.affine pins.readouts
    protocol context affineBytes readoutBytes
  let .object fields := context | none
  literal? "scicert-e2e-scientific-context/0.1" (← field? fields "format")
  literal? "e2e-geoscience/v1" (← field? fields "case_id")
  let .object manifest ← field? fields "source" | none
  literal? pins.model (← field? manifest "identity")
  let schedule ← readSchedule bits affine
  guard (schedule.lower < schedule.upper ∧ !schedule.times.isEmpty ∧
    (schedule.times.zip schedule.times.tail).all (fun (a, b) => decide (a < b)))
  let unit ← readUnit pins (← field? fields "model_target")
  let observations ← readSupport bits pins schedule (← field? fields "observation_support")
  let readouts ← readAffineRoster protocol readoutBytes
  if checked : unit = dimensionless ∧ observations.map Observation.time = schedule.times ∧
      List.Perm (observations.flatMap Observation.channels) (readouts.map readingProjection) ∧
      (∀ time ∈ schedule.times, schedule.lower ≤ time ∧ time ≤ schedule.upper) then
    return ⟨schedule, unit, observations, readouts, checked.1, checked.2.1, checked.2.2.1, checked.2.2.2⟩
  else none

def replayBytes (limits : Limits) (bits : Nat) (pins : Pins)
    (protocolBytes contextBytes affineBytes readoutBytes : List UInt8) : Option Replay := do
  let protocol ← decodeBytes some protocolBytes limits
  let context ← decodeBytes some contextBytes limits
  let affine ← decodeBytes some affineBytes limits
  replay bits pins protocol context affine affineBytes readoutBytes

def FromOriginal (bits : Nat) (pins : Pins) (protocolBytes contextBytes affineBytes readoutBytes : List UInt8)
    (result : Replay) : Prop :=
  ∃ protocol context affine, Grammar.ByteDocument protocolBytes protocol ∧
    Grammar.ByteDocument contextBytes context ∧ Grammar.ByteDocument affineBytes affine ∧
    replay bits pins protocol context affine affineBytes readoutBytes = some result

theorem replayBytes_sound {limits bits pins protocolBytes contextBytes affineBytes readoutBytes result}
    (accepted : replayBytes limits bits pins protocolBytes contextBytes affineBytes readoutBytes = some result) :
    FromOriginal bits pins protocolBytes contextBytes affineBytes readoutBytes result := by
  unfold replayBytes at accepted
  obtain ⟨protocol, readProtocol, remaining⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨context, readContext, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨affine, readAffine, replayed⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, protocolOriginal, _, sameProtocol⟩ := decodeBytes_sound readProtocol
  obtain ⟨_, contextOriginal, _, sameContext⟩ := decodeBytes_sound readContext
  obtain ⟨_, affineOriginal, _, sameAffine⟩ := decodeBytes_sound readAffine
  cases Option.some.inj sameProtocol
  cases Option.some.inj sameContext
  cases Option.some.inj sameAffine
  exact ⟨_, _, _, protocolOriginal, contextOriginal, affineOriginal, replayed⟩

theorem Replay.real_support (result : Replay) {row : Observation} (retained : row ∈ result.observations) :
    (row.time : ℝ) ∈ Set.Icc (result.schedule.lower : ℝ) (result.schedule.upper : ℝ) := by
  have scheduled : row.time ∈ result.schedule.times := by
    rw [← result.times_exact]
    exact List.mem_map.mpr ⟨row, retained, rfl⟩
  obtain ⟨lower, upper⟩ := result.within _ scheduled
  exact ⟨by exact_mod_cast lower, by exact_mod_cast upper⟩

end GeoLean.Statistics.E2EAffineContext

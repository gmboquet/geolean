import GeoLean.Statistics.BoundedIID
import GeoLean.Wire.ResourceSoundness
import GeoLean.Wire.Fields

namespace GeoLean.Statistics.BoundedIIDSource
open GeoLean.Wire
open GeoLean.Statistics.BoundedIID

/-- A requested scientific claim contains no producer proof or witness degree. -/
structure Claim where
  count : Nat
  lower : ℚ
  upper : ℚ
  numericalError : ℚ
  samplingRadius : ℚ
  totalRadius : ℚ
  risk : ℚ
  deriving DecidableEq

def Claim.parameters (c : Claim) (degree : Nat) : Parameters :=
  ⟨c.count, c.lower, c.upper, c.numericalError, c.samplingRadius,
    c.totalRadius, c.risk, degree⟩

def claim (p : Parameters) : Claim :=
  ⟨p.count, p.lower, p.upper, p.numericalError, p.samplingRadius,
    p.totalRadius, p.risk⟩

def Claim.coverage (c : Claim) : Prop := Coverage (c.parameters 0)

theorem coverage_is_claim (p : Parameters) : Coverage p = (claim p).coverage := rfl

abbrev object? := Fields.object?
abbrev field? := Fields.field?
abbrev literal? := Fields.literal?
abbrev natural? := Fields.natural?
abbrev rational? := Fields.rational? 256

theorem rational_has_text_meaning {value : Value} {q : ℚ}
    (accepted : rational? value = some q) :
    ∃ text, value = .string text ∧ NumericText.RationalText 256 text q :=
  Fields.rational_has_text_meaning accepted

def decodeClaim (value : Value) : Option Claim := do
  let fields ← object? ["format", "count", "support", "numerical_error",
    "sampling_radius", "total_radius", "risk", "target"] value
  literal? "scicert-bounded-iid-claim/0.1" (← field? fields "format")
  literal? "common-expectation/v1" (← field? fields "target")
  let count ← natural? 2147483647 (← field? fields "count")
  if count = 0 then none else do
    let support ← object? ["lower", "upper"] (← field? fields "support")
    let lower ← rational? (← field? support "lower")
    let upper ← rational? (← field? support "upper")
    let numerical ← rational? (← field? fields "numerical_error")
    let sampling ← rational? (← field? fields "sampling_radius")
    let total ← rational? (← field? fields "total_radius")
    let risk ← rational? (← field? fields "risk")
    some ⟨count, lower, upper, numerical, sampling, total, risk⟩

def decodePacket (value : Value) : Option Parameters := do
  let fields ← object? ["format", "claim", "witness"] value
  literal? "scicert-bounded-iid/0.1" (← field? fields "format")
  let requested ← decodeClaim (← field? fields "claim")
  let witness ← object? ["degree"] (← field? fields "witness")
  let degree ← natural? 32 (← field? witness "degree")
  some (requested.parameters degree)

abbrev decodeBytes := @Fields.decodeBytes

theorem decodeBytes_sound {α : Type} {decode : Value → Option α}
    {bytes limits result} (accepted : decodeBytes decode bytes limits = some result) :
    ∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
      decode value = some result := Fields.decodeBytes_sound accepted

/-- The byte-indexed semantic statement exposes exact grammar/limits, the
decoded scientific parameters and the separately decoded request. Coverage is
derived from this statement; it is never an input field of the certificate. -/
def Meaning (packet request : List UInt8) (limits : Limits) (requested : Claim) : Prop :=
  ∃ source goal parameters,
    Grammar.ByteDocument packet source ∧ Grammar.Admissible limits packet source ∧
    decodePacket source = some parameters ∧
    Grammar.ByteDocument request goal ∧ Grammar.Admissible limits request goal ∧
    decodeClaim goal = some requested ∧ claim parameters = requested ∧ Valid parameters

structure OriginalCertificate (packet request : List UInt8) (limits : Limits)
    (requested : Claim) where
  parameters : Parameters
  packet_decoded : decodeBytes decodePacket packet limits = some parameters
  request_decoded : decodeBytes decodeClaim request limits = some requested
  exact_claim : claim parameters = requested
  valid : Valid parameters

theorem OriginalCertificate.source_meaning {packet request limits requested}
    (certificate : OriginalCertificate packet request limits requested) :
    Meaning packet request limits requested := by
  obtain ⟨source, grammar, resources, decoded⟩ := decodeBytes_sound certificate.packet_decoded
  obtain ⟨goal, goalGrammar, goalResources, goalDecoded⟩ := decodeBytes_sound certificate.request_decoded
  exact ⟨source, goal, certificate.parameters, grammar, resources, decoded,
    goalGrammar, goalResources, goalDecoded, certificate.exact_claim, certificate.valid⟩

theorem meaning_coverage {packet request limits requested}
    (meaning : Meaning packet request limits requested) : requested.coverage := by
  obtain ⟨_, _, parameters, _, _, _, _, _, _, exactClaim, valid⟩ := meaning
  rw [← exactClaim, ← coverage_is_claim]
  exact coverage parameters valid

theorem OriginalCertificate.sound {packet request limits requested}
    (certificate : OriginalCertificate packet request limits requested) :
    Meaning packet request limits requested ∧ requested.coverage :=
  ⟨certificate.source_meaning, meaning_coverage certificate.source_meaning⟩

inductive Failure where
  | requestRejected
  | packetRejected
  | claimMismatch
  | invalidWitness
  deriving DecidableEq, Repr

/-- Check the selected claim and the original producer witness at the standalone source entry. -/
def replay (packet request : List UInt8) (limits : Limits) :
    Except Failure (Σ requested : Claim, OriginalCertificate packet request limits requested) :=
  match requestExact : decodeBytes decodeClaim request limits with
  | none => .error .requestRejected
  | some requested =>
    match packetExact : decodeBytes decodePacket packet limits with
    | none => .error .packetRejected
    | some parameters =>
      if exactClaim : claim parameters = requested then
        if valid : Valid parameters then
          .ok ⟨requested, ⟨parameters, packetExact, requestExact, exactClaim, valid⟩⟩
        else .error .invalidWitness
      else .error .claimMismatch

/-- Replay succeeds exactly when the original request and witness decode,
the whole typed claim agrees, and the mathematical witness is valid. -/
theorem replay_admitted_iff {packet request : List UInt8} {limits : Limits} :
    (replay packet request limits).toOption.isSome = true ↔
      ∃ requested parameters,
        decodeBytes decodeClaim request limits = some requested ∧
        decodeBytes decodePacket packet limits = some parameters ∧
        claim parameters = requested ∧ Valid parameters := by
  unfold replay
  split
  · rename_i requestRead
    simp [requestRead, Except.toOption]
  · rename_i requested requestRead
    split
    · rename_i packetRead
      simp [requestRead, packetRead, Except.toOption]
    · rename_i parameters packetRead
      by_cases exactClaim : claim parameters = requested
      · by_cases valid : Valid parameters <;>
          simp [requestRead, packetRead, exactClaim, valid, Except.toOption]
      · simp [requestRead, packetRead, exactClaim, Except.toOption]

theorem replay_result_meaning {packet request : List UInt8} {limits : Limits}
    (checked : Σ requested : Claim, OriginalCertificate packet request limits requested) :
    Meaning packet request limits checked.1 ∧ checked.1.coverage :=
  checked.2.sound

#print axioms rational_has_text_meaning
#print axioms decodeBytes_sound
#print axioms OriginalCertificate.source_meaning
#print axioms meaning_coverage
#print axioms OriginalCertificate.sound
#print axioms replay_admitted_iff
#print axioms replay_result_meaning
end GeoLean.Statistics.BoundedIIDSource

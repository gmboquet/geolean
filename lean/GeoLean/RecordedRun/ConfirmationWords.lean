import GeoLean.RecordedRun.FixedCampaign

/-! The host authenticates the witness, measures the request and outcome
identities and verifies the audit chain. This checker interprets the original
JSON documents and preserves the ordered correspondence, including failures. -/
namespace GeoLean.RecordedRun.ConfirmationWords

open GeoLean.Wire GeoLean.Wire.Fields GeoLean.RecordedRun.FixedCampaign

structure Origin where
  issuer : String
  source : String
  key : String

structure Pins where
  request : String
  procedure : String
  registrationHead : String
  origin : Origin

structure Originals where
  witnessedCampaign : List UInt8
  request : List UInt8
  transcript : List UInt8
  outcomes : List UInt8

private def text? : Value → Option String
  | .string value => if value.isEmpty then none else some value
  | _ => none

private def hex (c : Char) : Bool := ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

private def digest? (value : Value) : Option String := do
  let text ← text? value
  guard (text.toList.take 7 = "sha256:".toList ∧ text.toList.length = 71 ∧ (text.toList.drop 7).all hex)
  return text

private def word? : Value → Option (Option String)
  | .null => some none
  | .string text => if text.toList.length = 16 ∧ text.toList.all hex then some (some text) else none
  | _ => none

def decodeRequest (pins : Pins) (campaign : Campaign) (value : Value) : Option Unit := do
  let fields ← object? ["format", "campaign_sha256", "procedure_sha256", "generation_sha256", "word_origin_plan",
    "registration_head", "confirmation_sample_sha256", "word_count"] value
  literal? "scicert-confirmation-word-origin-request/1" (← field? fields "format")
  literal? campaign.header.protocol (← field? fields "campaign_sha256")
  literal? pins.procedure (← field? fields "procedure_sha256")
  literal? campaign.header.generation (← field? fields "generation_sha256")
  literal? pins.registrationHead (← field? fields "registration_head")
  literal? campaign.header.confirmation (← field? fields "confirmation_sample_sha256")
  let count ← natural? campaign.header.sampleSize (← field? fields "word_count")
  guard (count = campaign.count .confirmation)
  let plan ← object? ["format", "issuer", "source_sha256", "key_sha256", "encoding"] (← field? fields "word_origin_plan")
  literal? "scicert-confirmation-word-origin-plan/1" (← field? plan "format")
  literal? pins.origin.issuer (← field? plan "issuer")
  literal? pins.origin.source (← field? plan "source_sha256")
  literal? pins.origin.key (← field? plan "key_sha256")
  literal? "one-u64-big-endian-or-unavailable-per-registered-confirmation-slot" (← field? plan "encoding")

def decodeTranscript (request : String) (value : Value) : Option (List (Option String)) := do
  let fields ← object? ["format", "request_sha256", "words"] value
  literal? "scicert-confirmation-word-origin-transcript/1" (← field? fields "format")
  literal? request (← field? fields "request_sha256")
  array? word? (← field? fields "words")

structure RecordedOutcome where
  record : String
  specimen : String
  encodingDigest : String
  status : Status
  word : Option String

private def decodeOutcome (value : Value) : Option RecordedOutcome := do
  let fields ← object? ["record_id", "archive_identity", "specimen_identity", "exposure_id", "source_observation_id",
    "campaign_id", "origin", "partition", "status", "diagnostic", "values", "encoding_digest", "history_draw"] value
  literal? "confirmation" (← field? fields "partition")
  let record ← text? (← field? fields "record_id")
  let specimen ← text? (← field? fields "specimen_identity")
  let encoding ← digest? (← field? fields "encoding_digest")
  let draw ← field? fields "history_draw"
  match ← field? fields "status", ← field? fields "diagnostic", ← field? fields "values" with
  | .string "FAILED", .string "CONTROLLED_RANDOM_WORD_UNAVAILABLE", .null =>
    match draw with
    | .null => return ⟨record, specimen, encoding, .failed, none⟩
    | _ => none
  | .string "COMPLETED", .null, .object _ =>
    let drawFields ← object? ["uniform_u64_be", "history_id"] draw
    let some word ← word? (← field? drawFields "uniform_u64_be") | none
    let _ ← text? (← field? drawFields "history_id")
    return ⟨record, specimen, encoding, .completed, some word⟩
  | _, _, _ => none

def decodeOutcomes (value : Value) : Option (List RecordedOutcome) := do
  let fields ← object? ["fit", "calibration", "confirmation"] value
  let .array _ ← field? fields "fit" | none
  let .array _ ← field? fields "calibration" | none
  array? decodeOutcome (← field? fields "confirmation")

def RecordedOutcome.Bound (outcome : RecordedOutcome) (slot : Row) (word : Option String) : Prop :=
  outcome.record = slot.run.id ∧ outcome.specimen = slot.sample.specimen ∧
  outcome.encodingDigest = slot.outcome.reward ∧ outcome.status = slot.outcome.status ∧
  outcome.word = word ∧ outcome.status = (if word.isSome then .completed else .failed)

instance (outcome : RecordedOutcome) (slot : Row) (word : Option String) : Decidable (outcome.Bound slot word) := by
  unfold RecordedOutcome.Bound
  infer_instance

def confirmationSlots (campaign : Campaign) : List Row :=
  campaign.rows.filter fun row => decide (row.sample.partition = .confirmation)

def checkSlots : List Row → List (Option String) → List RecordedOutcome → Bool
  | [], [], [] => true
  | slot :: slots, word :: words, outcome :: outcomes =>
    decide (outcome.Bound slot word) && checkSlots slots words outcomes
  | _, _, _ => false

theorem checkSlots_sound {slots words outcomes} (accepted : checkSlots slots words outcomes = true) :
    slots.length = words.length ∧ List.Forall₂ (fun pair outcome => outcome.Bound pair.1 pair.2)
      (slots.zip words) outcomes := by
  induction slots generalizing words outcomes with
  | nil => cases words <;> cases outcomes <;> simp_all [checkSlots]
  | cons slot slots ih =>
    cases words with
    | nil => simp [checkSlots] at accepted
    | cons word words =>
      cases outcomes with
      | nil => simp [checkSlots] at accepted
      | cons outcome outcomes =>
        simp only [checkSlots, Bool.and_eq_true] at accepted
        obtain ⟨head, tail⟩ := accepted
        obtain ⟨length, rest⟩ := ih tail
        exact ⟨congrArg Nat.succ length, .cons (of_decide_eq_true head) rest⟩

structure Replayed where
  witnessed : WitnessedCampaign
  words : List (Option String)
  outcomes : List RecordedOutcome

def replay (pins : Pins) (raw : Originals) (limits : Limits := {}) : Option Replayed := do
  let witnessed ← replayWitnessed raw.witnessedCampaign limits
  let () ← decodeBytes (decodeRequest pins witnessed.campaign) raw.request limits
  let words ← decodeBytes (decodeTranscript pins.request) raw.transcript limits
  let outcomes ← decodeBytes decodeOutcomes raw.outcomes limits
  guard (checkSlots (confirmationSlots witnessed.campaign) words outcomes = true)
  return ⟨witnessed, words, outcomes⟩

structure Evidence (pins : Pins) (raw : Originals) (limits : Limits) (result : Replayed) : Prop where
  campaign : replayWitnessed raw.witnessedCampaign limits = some result.witnessed
  request : decodeBytes (decodeRequest pins result.witnessed.campaign) raw.request limits = some ()
  transcript : decodeBytes (decodeTranscript pins.request) raw.transcript limits = some result.words
  outcomes : decodeBytes decodeOutcomes raw.outcomes limits = some result.outcomes
  count : (confirmationSlots result.witnessed.campaign).length = result.words.length
  slots : List.Forall₂ (fun pair outcome => outcome.Bound pair.1 pair.2)
    ((confirmationSlots result.witnessed.campaign).zip result.words) result.outcomes

theorem replay_sound {pins raw limits result} (accepted : replay pins raw limits = some result) :
    Evidence pins raw limits result := by
  obtain ⟨witnessed, campaign, rest⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨request, requestRead, rest⟩ := Option.bind_eq_some_iff.mp rest
  cases request
  obtain ⟨words, transcript, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨outcomes, outcomesRead, rest⟩ := Option.bind_eq_some_iff.mp rest
  by_cases checked : checkSlots (confirmationSlots witnessed.campaign) words outcomes = true
  · have same : (⟨witnessed, words, outcomes⟩ : Replayed) = result := by simpa [guard, checked] using rest
    subst result
    obtain ⟨count, slots⟩ := checkSlots_sound checked
    exact ⟨campaign, requestRead, transcript, outcomesRead, count, slots⟩
  · simp [guard, checked] at rest

theorem Evidence.original_documents {pins raw limits result} (checked : Evidence pins raw limits result) :
    (∃ request, Grammar.ByteDocument raw.request request ∧ Grammar.Admissible limits raw.request request ∧
      decodeRequest pins result.witnessed.campaign request = some ()) ∧
    (∃ transcript, Grammar.ByteDocument raw.transcript transcript ∧ Grammar.Admissible limits raw.transcript transcript ∧
      decodeTranscript pins.request transcript = some result.words) ∧
    (∃ outcomes, Grammar.ByteDocument raw.outcomes outcomes ∧ Grammar.Admissible limits raw.outcomes outcomes ∧
      decodeOutcomes outcomes = some result.outcomes) :=
  ⟨decodeBytes_sound checked.request, decodeBytes_sound checked.transcript, decodeBytes_sound checked.outcomes⟩

#print axioms checkSlots_sound
#print axioms replay_sound
#print axioms Evidence.original_documents

end GeoLean.RecordedRun.ConfirmationWords

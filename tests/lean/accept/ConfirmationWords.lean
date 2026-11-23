import GeoLean.RecordedRun.ConfirmationWords
import GeoLean.Wire.CanonicalEncoding

namespace GeoLean.ConfirmationWordsFixture

open GeoLean.RecordedRun.ConfirmationWords GeoLean.Wire

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private def encode (value : Value) : List UInt8 := (Canonical.canonicalEncode value).toOption.getD []

private def digest (digit : Char) : String := "sha256:" ++ String.mk (List.replicate 64 digit)

private def pins : Pins := ⟨digest '1', digest '2', digest '3', ⟨"independent:words", digest '4', digest '5'⟩⟩
private def selectedWord := "0123456789abcdef"

private def row (index : Nat) (partition status reward : String) : Value :=
  let suffix := toString index
  let run := "run" ++ suffix
  let event := "event" ++ suffix
  let specimen := "specimen" ++ suffix
  let source := "source" ++ suffix
  let exposure := "exposure" ++ suffix
  .array [
    .object [("index", .integer index), ("specimen", .string specimen), ("observation", .string source),
      ("partition", .string partition)],
    .array [.string run, .string event, .string (digest '6'), .string (digest '7'), .integer index,
      .string specimen, .integer (index + 3), .integer 10],
    .array [.string exposure, .string run, .string event, .string (digest '7'), .string source, .array [],
      .integer (8 + 2 * index), .integer (9 + 2 * index), .integer 20],
    .array [.string ("feedback" ++ suffix), .string run, .string exposure, .string reward, .string status,
      .integer (16 + 2 * index), .integer (17 + 2 * index), .integer 30]]

private def projection : Value := .array [.string "geolean-witnessed-fixed-campaign-projection/1", .integer 7,
  .array [.string "geolean-fixed-campaign-projection/1", .array [.string (digest '6'), .string (digest '7'),
    .string (digest '8'), .string (digest '9'), .string (digest '0'), .integer 4, .integer 0, .integer 1,
    .integer 2, .integer 16, .integer 24],
    .array [row 0 "fit" "COMPLETED" (digest 'a'), row 1 "calibration" "COMPLETED" (digest 'b'),
      row 2 "confirmation" "COMPLETED" (digest 'c'), row 3 "confirmation" "FAILED" (digest 'd')]]]

private def request (registrationHead := pins.registrationHead) : Value :=
  .object [("format", .string "scicert-confirmation-word-origin-request/1"),
    ("campaign_sha256", .string (digest '6')), ("procedure_sha256", .string pins.procedure),
    ("generation_sha256", .string (digest '7')), ("registration_head", .string registrationHead),
    ("confirmation_sample_sha256", .string (digest '0')), ("word_count", .integer 2),
    ("word_origin_plan", .object [("format", .string "scicert-confirmation-word-origin-plan/1"),
      ("encoding", .string "one-u64-big-endian-or-unavailable-per-registered-confirmation-slot"),
      ("issuer", .string pins.origin.issuer), ("source_sha256", .string pins.origin.source),
      ("key_sha256", .string pins.origin.key)])]

private def transcript (words : List Value) : Value :=
  .object [("format", .string "scicert-confirmation-word-origin-transcript/1"),
    ("request_sha256", .string pins.request), ("words", .array words)]

private def outcome (index : Nat) (reward : String) (word : Option String) : Value :=
  let suffix := toString index
  let (status, diagnostic, values, draw) := match word with
    | none => ("FAILED", Value.string "CONTROLLED_RANDOM_WORD_UNAVAILABLE", Value.null, Value.null)
    | some word => ("COMPLETED", Value.null, Value.object [("diffusion_qoi", .string "1/2")],
        Value.object [("uniform_u64_be", .string word), ("history_id", .string "gradual")])
  .object [("record_id", .string ("event" ++ suffix)), ("archive_identity", .string ("archive" ++ suffix)),
    ("specimen_identity", .string ("specimen" ++ suffix)), ("exposure_id", .string ("exposure" ++ suffix)),
    ("source_observation_id", .string ("observation" ++ suffix)), ("campaign_id", .string "campaign"),
    ("origin", .string "controlled-fixed-n-draw"), ("partition", .string "confirmation"),
    ("status", .string status), ("diagnostic", diagnostic), ("values", values),
    ("encoding_digest", .string reward), ("history_draw", draw)]

private def completed := outcome 2 (digest 'c') (some selectedWord)
private def unavailable := outcome 3 (digest 'd') none

private def outcomeDocument (confirmation : List Value) : List UInt8 :=
  encode (.object [("fit", .array []), ("calibration", .array []), ("confirmation", .array confirmation)])

private def original : Originals := ⟨encode projection, encode (request pins.registrationHead),
  encode (transcript [.string selectedWord, .null]), outcomeDocument [completed, unavailable]⟩

theorem keeps_completed_and_unavailable : ((replay pins original).map fun result => result.words) =
    some [some selectedWord, none] := by decide +kernel

theorem changed_word_refused : (replay pins {original with
    transcript := encode (transcript [.string "1123456789abcdef", .null])}).isNone := by decide +kernel

theorem reordered_outcomes_refused : (replay pins {original with
    transcript := encode (transcript [.null, .string selectedWord]),
    outcomes := outcomeDocument [unavailable, completed]}).isNone := by decide +kernel

theorem unavailable_slot_omission_refused : (replay pins {original with
    transcript := encode (transcript [.string selectedWord]), outcomes := outcomeDocument [completed]}).isNone := by decide +kernel

theorem wrong_registration_prefix_refused : (replay pins {original with
    request := encode (request (digest 'e'))}).isNone := by decide +kernel

theorem changed_reward_refused : (replay pins {original with outcomes := outcomeDocument [
    outcome 2 (digest 'e') (some selectedWord), unavailable]}).isNone := by decide +kernel

#print axioms keeps_completed_and_unavailable
#print axioms changed_word_refused
#print axioms reordered_outcomes_refused
#print axioms unavailable_slot_omission_refused
#print axioms wrong_registration_prefix_refused
#print axioms changed_reward_refused

end GeoLean.ConfirmationWordsFixture

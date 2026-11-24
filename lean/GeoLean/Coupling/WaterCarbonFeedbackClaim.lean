import GeoLean.Coupling.WaterCarbonFeedbackReplay
import GeoLean.Wire.CanonicalEncoding

/-! Decode the conditional balance and measured-control projection from the
original claim bytes. The adapter checks this projection under the approved
original-role roster. Signatures and release authority are host premises. -/
namespace GeoLean.Coupling.WaterCarbonFeedbackClaim

open GeoLean.Coupling.WaterCarbonFeedbackBalance (Review StockComparison StockPair TerminalReview)
open GeoLean.Coupling.WaterCarbonFeedbackReplay (Approval Originals Claim Replayed Verified verify
  reportProjectionMatches reportProjectionMatches_exact claimProjectionMatches claimProjectionMatches_exact)
open GeoLean.Validation.RegisteredAllowanceCriteria (Decision)
open GeoLean.Validation.SharedSystematicConsistency (Band)
open GeoLean.Wire GeoLean.Wire.Fields

private def stateNames := ["receiving-water-volume", "dissolved-carbon-stock"]

def decisionName : Decision → String
  | .within => "WITHIN_TOLERANCE"
  | .rejected => "REJECTED"
  | .unresolved => "OPEN"

private def decision? : Value → Option Decision
  | .string "WITHIN_TOLERANCE" => some .within
  | .string "REJECTED" => some .rejected
  | .string "OPEN" => some .unresolved
  | _ => none

private def statePair? (read : Value → Option α) (value : Value) : Option (α × α) := do
  let fields ← object? stateNames value
  return (← field? fields "receiving-water-volume" >>= read,
    ← field? fields "dissolved-carbon-stock" >>= read)

private def band? (bits : Nat) : Value → Option Band
  | .array [lower, upper] => do
    let lo ← rational? bits lower
    let hi ← rational? bits upper
    guard (lo ≤ hi)
    return (lo, hi)
  | _ => none

private def nullable? (read : Value → Option α) : Value → Option (Option α)
  | .null => some none
  | value => some <$> read value

private def stockRow? (bits : Nat) (value : Value) : Option StockComparison := do
  let fields ← object? ["signed_budget_endpoint", "maximum_absolute_balance_error",
    "balance_residual_enclosure", "conditional_status"] value
  let target ← field? fields "signed_budget_endpoint" >>= rational? bits
  let tolerance ← field? fields "maximum_absolute_balance_error" >>= rational? bits
  guard (0 ≤ tolerance)
  let residual ← field? fields "balance_residual_enclosure" >>= nullable? (band? bits)
  let claimed ← field? fields "conditional_status" >>= decision?
  let row : StockComparison := ⟨target, tolerance, residual⟩
  guard (row.decision = claimed)
  return row

private def checkpoint? (bits : Nat) (value : Value) : Option (ℚ × StockPair) := do
  let fields ← object? ["time_seconds", "balance_checks"] value
  return (← field? fields "time_seconds" >>= rational? bits,
    ← field? fields "balance_checks" >>= statePair? (stockRow? bits))

private def fieldDecision? (value : Value) : Option Decision := do
  let fields ← object? ["conditional_status"] value
  field? fields "conditional_status" >>= decision?

def decodeClaim (bits : Nat) (value : Value) : Option Claim := do
  let .object entries := value | none
  let horizon ← field? entries "baseline_balance_checks" >>= nullable? (statePair? (stockRow? bits))
  let keys := ["baseline_balance_checks", "baseline_checkpoint_checks", "controls", "conditional_status"]
  let fields ← object? (if horizon.isSome then keys else "legacy_terminal_candidate" :: keys) value
  let terminal ← match horizon with
    | some paired => pure (TerminalReview.enclosed paired)
    | none => TerminalReview.candidateOnly <$>
        (field? fields "legacy_terminal_candidate" >>= statePair? (rational? bits))
  let dated ← field? fields "baseline_checkpoint_checks" >>= nullable? (array? (checkpoint? bits))
  let (water, carbon) ← field? fields "controls" >>= statePair? fieldDecision?
  let status ← field? fields "conditional_status" >>= decision?
  return ⟨⟨terminal, dated.getD [], water, carbon⟩, status⟩

private def decimalDigits (n : Nat) : List Char :=
  Nat.toDigitsCore 10 (n.log2 + 1) n []

/-- Keep signed rational spelling reducible during kernel replay. -/
private def rationalValue (value : ℚ) : Value :=
  let numerator := match value.num with
    | .ofNat n => decimalDigits n
    | .negSucc n => '-' :: decimalDigits (n + 1)
  .string (String.mk (numerator ++ '/' :: decimalDigits value.den))

private def statePairValue (write : α → Value) (pair : α × α) : Value :=
  .object [("receiving-water-volume", write pair.1), ("dissolved-carbon-stock", write pair.2)]

private def stockRowValue (row : StockComparison) : Value :=
  let residual := row.residual.map fun band => Value.array [rationalValue band.1, rationalValue band.2]
  .object [("signed_budget_endpoint", rationalValue row.expected),
    ("maximum_absolute_balance_error", rationalValue row.tolerance),
    ("balance_residual_enclosure", residual.getD .null), ("conditional_status", .string (decisionName row.decision))]

private def checkpointValue (entry : ℚ × StockPair) : Value :=
  .object [("time_seconds", rationalValue entry.1), ("balance_checks", statePairValue stockRowValue entry.2)]

/-- Project the checked report. The aggregate verdict is computed from its rows. -/
def reviewValue (report : Review) : Value :=
  let terminal := match report.horizon with
    | .enclosed rows => [("baseline_balance_checks", statePairValue stockRowValue rows)]
    | .candidateOnly point => [("baseline_balance_checks", .null),
        ("legacy_terminal_candidate", statePairValue rationalValue point)]
  let dated : Value := if report.dated.isEmpty then .null else .array (report.dated.map checkpointValue)
  let control (status : Decision) := Value.object [("conditional_status", .string (decisionName status))]
  .object (terminal ++ [("baseline_checkpoint_checks", dated),
    ("controls", statePairValue control (report.waterControl, report.carbonControl)),
    ("conditional_status", .string (decisionName report.decision))])

structure ProjectedClaim (limits : Limits) (bits : Nat) (report : Review) where
  bytes : List UInt8
  canonical : Canonical.canonicalEncode (reviewValue report) limits = .ok bytes
  decoded : decodeBytes (decodeClaim bits) bytes limits = some ⟨report, report.decision⟩

/-- Emit a claim only when the existing bounded decoder recovers the whole
report and its separately checked verdict from the canonical bytes. -/
def projectReview (limits : Limits) (bits : Nat) (report : Review) :
    Option (ProjectedClaim limits bits report) :=
  match canonical : Canonical.canonicalEncode (reviewValue report) limits with
  | .error _ => none
  | .ok bytes =>
    match decoded : decodeBytes (decodeClaim bits) bytes limits with
    | none => none
    | some claim =>
      if agrees : claim.report = report ∧ claim.decision = report.decision then
        have exactClaim : claim = ⟨report, report.decision⟩ := by
          cases claim
          exact congrArg₂ Claim.mk agrees.1 agrees.2
        some ⟨bytes, canonical, decoded.trans (congrArg some exactClaim)⟩
      else none

def projectReplay {limits approved sources} (bits : Nat) (replayed : Replayed limits approved sources) :
    Option (ProjectedClaim limits bits replayed.report) :=
  projectReview limits bits replayed.report

structure Accepted (limits : Limits) (bits : Nat) (approved : Approval) (sources : Originals)
    (raw : List UInt8) where
  claim : Claim
  decoded : decodeBytes (decodeClaim bits) raw limits = some claim
  verified : Verified limits approved sources claim

def verifyBytes (limits : Limits) (bits : Nat) (approved : Approval) (sources : Originals)
    (raw : List UInt8) : Option (Accepted limits bits approved sources raw) := do
  let ⟨claim, decoded⟩ ← (decodeBytes (decodeClaim bits) raw limits).attach
  let verified ← (verify limits approved sources claim).toOption
  return ⟨claim, decoded, verified⟩

private theorem attachExact {α : Type} {decoded : Option α} {value : α} (exact : decoded = some value) :
    decoded.attach = some ⟨value, exact⟩ := by
  subst decoded
  rfl

theorem Accepted.exact {limits bits approved sources raw}
    (accepted : Accepted limits bits approved sources raw) :
    verifyBytes limits bits approved sources raw = some accepted := by
  cases accepted with
  | mk claim decoded verified =>
      simp [verifyBytes, attachExact decoded, verified.exact, Except.toOption]

/-- A projected claim reuses the same admitted replay and closes the existing
claim verifier with exact agreement on every report projection. -/
def ProjectedClaim.accepted {limits bits approved sources} {replayed : Replayed limits approved sources}
    (projection : ProjectedClaim limits bits replayed.report) :
    {accepted : Accepted limits bits approved sources projection.bytes //
      verifyBytes limits bits approved sources projection.bytes = some accepted} :=
  let accepted := Accepted.mk ⟨replayed.report, replayed.report.decision⟩ projection.decoded
    (Verified.fromProjections replayed rfl rfl rfl rfl rfl)
  ⟨accepted, accepted.exact⟩

structure ControlledFeedbackContext where
  publication : String
  proofRequest : String
  linkGraph : String
  publishedApproval : String
  replayApproval : String
  candidate : String × String × String

private def asciiBytes (text : String) : List UInt8 := text.toUTF8.data.toList

/-- Insert the already canonical claim between the sorted context fields.
The wrapper uses the certified claim bytes directly. -/
def controlledFeedbackBytes (context : ControlledFeedbackContext) (model : String)
    (claimBytes : List UInt8) : List UInt8 :=
  let candidate := Value.object [("source_digest", .string context.candidate.1),
    ("build_digest", .string context.candidate.2.1), ("registry_digest", .string context.candidate.2.2)]
  let header := Canonical.candidate (.object [("candidate", candidate)])
  let suffix := Canonical.candidate (.object [("format", .string "geolean-water-carbon-controlled-feedback-statement/1"),
    ("role", .string "controlled_feedback"),
    ("declaration", .string "WaterCarbonFeedbackInput.checkedControlledFeedback"),
    ("publication_sha256", .string context.publication), ("proof_request_sha256", .string context.proofRequest),
    ("link_graph_sha256", .string context.linkGraph), ("published_approval_sha256", .string context.publishedApproval),
    ("replay_approval_sha256", .string context.replayApproval), ("model_sha256", .string model)])
  header.dropLast ++ asciiBytes ",\"claim\":" ++ claimBytes ++ asciiBytes "," ++ suffix.drop 1

/-- The host binds the measured context and selected files. The named
declaration proves both encodings describe the same admitted replay. -/
def ControlledFeedbackStatement (limits : Limits) (bits : Nat) (context : ControlledFeedbackContext)
    (approved : Approval) (sources : Originals) (claimBytes statementBytes : List UInt8) : Prop :=
  ∃ accepted : Accepted limits bits approved sources claimBytes,
    verifyBytes limits bits approved sources claimBytes = some accepted ∧
    Canonical.canonicalEncode (reviewValue accepted.claim.report) limits = .ok claimBytes ∧
    controlledFeedbackBytes context approved.model claimBytes = statementBytes

theorem ControlledFeedbackStatement.ofProjection {limits bits approved sources}
    (context : ControlledFeedbackContext)
    (replayed : Replayed limits approved sources) (projection : ProjectedClaim limits bits replayed.report) :
    ControlledFeedbackStatement limits bits context approved sources projection.bytes
      (controlledFeedbackBytes context approved.model projection.bytes) :=
  let checked := ProjectedClaim.accepted (replayed := replayed) projection
  ⟨checked.val, checked.property, projection.canonical, rfl⟩

/-- Assemble acceptance from independent equality checks tied to the same
replay and original claim decoder. -/
def Accepted.fromProjections {limits bits approved sources raw}
    (replayed : Option (Replayed limits approved sources)) (claim : Option Claim)
    (claimDecoded : decodeBytes (decodeClaim bits) raw limits = claim)
    (terminal : {b : Bool // reportProjectionMatches replayed claim Review.horizon = b})
    (dated : {b : Bool // reportProjectionMatches replayed claim Review.dated = b})
    (water : {b : Bool // reportProjectionMatches replayed claim Review.waterControl = b})
    (carbon : {b : Bool // reportProjectionMatches replayed claim Review.carbonControl = b})
    (summary : {b : Bool // claimProjectionMatches replayed claim Review.decision Claim.decision = b}) :
    Option {accepted : Accepted limits bits approved sources raw //
      verifyBytes limits bits approved sources raw = some accepted} := do
  if agreed : terminal.val = true ∧ dated.val = true ∧ water.val = true ∧ carbon.val = true ∧
      summary.val = true then
    let ⟨fresh, replayedExact⟩ ← replayed.attach
    let ⟨decoded, claimExact⟩ ← claim.attach
    let matched {α : Type} [DecidableEq α] (project : Review → α) :=
      reportProjectionMatches_exact replayed claim project replayedExact claimExact
    let verified := Verified.fromProjections fresh
      (matched Review.horizon (terminal.property.trans agreed.1))
      (matched Review.dated (dated.property.trans agreed.2.1))
      (matched Review.waterControl (water.property.trans agreed.2.2.1))
      (matched Review.carbonControl (carbon.property.trans agreed.2.2.2.1))
      (claimProjectionMatches_exact replayed claim Review.decision Claim.decision replayedExact claimExact
        (summary.property.trans agreed.2.2.2.2))
    let accepted := Accepted.mk decoded (claimDecoded.trans claimExact) verified
    return ⟨accepted, accepted.exact⟩
  else none

theorem Accepted.original_claim {limits bits approved sources raw}
    (accepted : Accepted limits bits approved sources raw) :
    ∃ value, Grammar.ByteDocument raw value ∧ Grammar.Admissible limits raw value ∧
      decodeClaim bits value = some accepted.claim :=
  decodeBytes_sound accepted.decoded

theorem Accepted.rejects_adverse {limits bits approved sources raw}
    (accepted : Accepted limits bits approved sources raw)
    (adverse : .rejected ∈ accepted.claim.report.decisions) : accepted.claim.decision = .rejected :=
  accepted.verified.rejects_adverse adverse

#print axioms Accepted.original_claim
#print axioms Accepted.rejects_adverse
#print axioms Accepted.exact
#print axioms Accepted.fromProjections
#print axioms ProjectedClaim.accepted
#print axioms GeoLean.Coupling.WaterCarbonFeedbackReplay.Verified.original_roles
#print axioms GeoLean.Coupling.WaterCarbonFeedbackReplay.Verified.stock_sound

end GeoLean.Coupling.WaterCarbonFeedbackClaim

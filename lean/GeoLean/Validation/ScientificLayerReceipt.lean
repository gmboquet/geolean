import GeoLean.Validation.QuantitativeValidationSource

/-! The adopted interval-validation projection of the public source-language
workflow. The host authenticates the original receipt and selects the source,
request, attachments and checked discrepancy decision independently. Lean
checks the reported bindings and authority limits on those original bytes. -/
namespace GeoLean.Validation.ScientificLayerReceipt

open GeoLean.Wire GeoLean.Wire.Fields
open QuantitativeValidationSource (Decision digest? nonEmptyString?)

inductive Identification where
  | point
  | setValued
  | unresolved
  deriving DecidableEq

structure Lineage where
  source : String
  checker : String
  context : String
  binding : String
  request : String
  attachments : List String
  deriving DecidableEq

structure Selection where
  lineage : Lineage
  checkedDecision : Decision
  checkedIdentification : Identification

structure Finding where
  status : Decision
  empiricalDecision : Decision
  identification : Identification
  phenomenonCoverageOpen : Bool
  deriving DecidableEq

structure Receipt where
  lineage : Lineage
  finding : Finding
  authorityRemainsOpen : Bool

private def decision? : Value → Option Decision
  | .string "LOCAL_DECISION_VERIFIED" => some .localDecisionVerified
  | .string "OPEN" => some .openOutcome
  | .string "REJECTED" => some .rejected
  | _ => none

private def identification? : Value → Option Identification
  | .string "point" => some .point
  | .string "set-valued" => some .setValued
  | .string "unresolved" => some .unresolved
  | _ => none

private def phenomenonCoverageOpen? : Value → Option Bool
  | .string "OPEN" => some true
  | .string "LOCAL_PIRT_COVERAGE_VERIFIED" => some false
  | _ => none

private def fields? : Value → Option (List (String × Value))
  | .object fields => some fields
  | _ => none

private def literalField? (fields : List (String × Value)) (name expected : String) :
    Option Unit := field? fields name >>= literal? expected

private def digestField? (fields : List (String × Value)) (name : String) : Option String :=
  field? fields name >>= digest?

private def boolField (fields : List (String × Value)) (name : String) (expected : Bool) : Bool :=
  match field? fields name with
  | some (.bool actual) => actual == expected
  | _ => false

private def allFalse (fields : List (String × Value)) (names : List String) : Bool :=
  names.all (fun name => boolField fields name false)

private def qualificationFlags := [
  "native_proof_established", "physical_qualification_established", "empirical_qualification_established"]

private def workflowFlags := qualificationFlags ++ [
  "admission_is_verified_compilation", "verified_compilation_established",
  "general_semantic_preservation_established", "native_execution_established",
  "independent_users_or_review_established", "scientific_qualification_established",
  "rsi_eligibility_established", "execution_is_scientific_verification"]

private def decode (bindingName : String) (raw : Value) : Option Receipt := do
  let root ← object? ["format", "status", "profile", "source", "module", "compiler",
    "request", "layers", "evidence", "authority", "identity"] raw
  literalField? root "format" "scicert-language-public-workflow/1"
  literalField? root "profile" "owned-scientific-denotations/v1"
  let _ ← digestField? root "identity"
  let source ← field? root "source" >>= fields?
  let sourcePin ← digestField? source "sha256"
  let request ← field? root "request" >>= fields?
  let requests ← field? request "verification_requests_sha256" >>= object? [bindingName]
  let requestPin ← digestField? requests bindingName
  let attachments ← field? request "attachments" >>= array? digest?
  guard (attachments.Nodup ∧ attachments ≠ [])
  let layers ← field? root "layers" >>= object? ["author", "admit", "compile", "execute", "verify", "replay"]
  let replayLayer ← field? layers "replay" >>= fields?
  literalField? replayLayer "status" "REPLAYED"
  literalField? replayLayer "verdict" "ESTABLISHED"
  literalField? replayLayer "source_sha256" sourcePin
  guard (boolField replayLayer "fresh_evaluation" true)
  let evidence ← field? root "evidence" >>= object? ["compilation", "execution", "admission", "verification"]
  let admission ← field? evidence "admission" >>= fields?
  literalField? admission "format" "scicert-language-scientific-admission/1"
  literalField? admission "source_sha256" sourcePin
  let contextPin ← digestField? admission "context_identity"
  literalField? replayLayer "context_identity" contextPin
  let bindings ← field? admission "bindings" >>= array? fields?
  let [admitted] := bindings.filter (fun item => (literalField? item "name" bindingName).isSome)
    | none
  literalField? admitted "category" "validation"
  literalField? admitted "profile" "interval_validation"
  let verification ← field? evidence "verification" >>= fields?
  literalField? verification "format" "scicert-language-scientific-verification/1"
  literalField? verification "source_sha256" sourcePin
  literalField? verification "context_identity" contextPin
  let checker ← digestField? verification "checker_build"
  let results ← field? verification "results" >>= fields?
  let finding ← field? results bindingName >>= fields?
  literalField? finding "format" "scicert-interval-quantitative-validation-witness/0.1"
  literalField? finding "checker_build" checker
  literalField? finding "adopted_request_sha256" requestPin
  let binding ← field? finding "language_binding" >>= fields?
  literalField? binding "format" "scicert-language-scientific-binding/1"
  literalField? binding "name" bindingName
  literalField? binding "category" "validation"
  literalField? binding "profile" "interval_validation"
  literalField? binding "source_sha256" sourcePin
  guard (boolField binding "verification_separate_from_admission" true)
  let status ← field? finding "status" >>= decision?
  let empiricalDecision ← field? finding "empirical_decision" >>= decision?
  let identification ← field? finding "identified_mode" >>= identification?
  let coverage ← field? finding "pirt_coverage" >>= fields?
  let coverageOpen ← field? coverage "status" >>= phenomenonCoverageOpen?
  literalField? finding "physical_qualification" "NOT_ESTABLISHED"
  literalField? finding "intended_use_qualification" "NOT_ESTABLISHED"
  let authority ← field? root "authority" >>= object? workflowFlags
  let openAuthority := allFalse authority workflowFlags &&
    allFalse finding (qualificationFlags ++ ["request_adoption_chronology_authenticated",
      "probabilistic_coverage_established"])
  return ⟨⟨sourcePin, checker, contextPin, bindingName, requestPin, attachments⟩,
    ⟨status, empiricalDecision, identification, coverageOpen⟩, openAuthority⟩

/-- The protocol may keep a favorable local assessment open when phenomenon
coverage is incomplete. It cannot turn an adverse or open assessment favorable. -/
def Finding.Consistent (finding : Finding) : Prop :=
  finding.status =
    if finding.phenomenonCoverageOpen && decide (finding.empiricalDecision = .localDecisionVerified)
    then .openOutcome else finding.empiricalDecision

instance (finding : Finding) : Decidable finding.Consistent := by
  unfold Finding.Consistent
  infer_instance

def Receipt.Admissible (receipt : Receipt) (selection : Selection) : Prop :=
  receipt.lineage = selection.lineage ∧ receipt.finding.empiricalDecision = selection.checkedDecision ∧
    receipt.finding.identification = selection.checkedIdentification ∧ receipt.finding.Consistent ∧
    receipt.authorityRemainsOpen = true

instance (receipt : Receipt) (selection : Selection) : Decidable (receipt.Admissible selection) := by
  unfold Receipt.Admissible
  infer_instance

/-- Read the original publication without converting a reported rerun into an
acquisition, proof or qualification receipt. -/
def replay (selection : Selection) (original : List UInt8) (limits : Limits) : Option Finding := do
  let receipt ← decodeBytes (decode selection.lineage.binding) original limits
  if receipt.Admissible selection then some receipt.finding else none

theorem replay_sound {selection original limits finding}
    (accepted : replay selection original limits = some finding) :
    ∃ (value : Value) (receipt : Receipt),
      Grammar.ByteDocument original value ∧ Grammar.Admissible limits original value ∧
      decode selection.lineage.binding value = some receipt ∧
      receipt.Admissible selection ∧ receipt.finding = finding := by
  unfold replay at accepted
  obtain ⟨receipt, decoded, selected⟩ := Option.bind_eq_some_iff.mp accepted
  split at selected
  · obtain ⟨value, document, admitted, described⟩ := decodeBytes_sound decoded
    exact ⟨value, receipt, document, admitted, described, by assumption, Option.some.inj selected⟩
  · contradiction

theorem replay_retains_checked_decision {selection original limits finding}
    (accepted : replay selection original limits = some finding) :
    finding.empiricalDecision = selection.checkedDecision ∧
    finding.identification = selection.checkedIdentification ∧ finding.Consistent := by
  obtain ⟨_, receipt, _, _, _, admissible, rfl⟩ := replay_sound accepted
  exact ⟨admissible.2.1, admissible.2.2.1, admissible.2.2.2.1⟩

#print axioms replay_sound
#print axioms replay_retains_checked_decision

end GeoLean.Validation.ScientificLayerReceipt

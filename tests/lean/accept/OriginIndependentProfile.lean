import GeoLean.General.AuthorityEffects

namespace GeoLean.OriginIndependentProfileFixture
open GeoLean.General

private def producer : SourceIndex := ⟨"profile-producer", 19⟩
private def reviewer : SourceIndex := ⟨"independent-reviewer", 23⟩
private def verifier : SourceIndex := ⟨"fixed-verifier", 29⟩
private def reviewSource : SourceIndex := ⟨"approved-review", 31⟩

private def contract : ProfileContract where
  name := "formal-reference-profile"
  version := "1.0.0"
  source := ⟨"original-profile-source", 41⟩
  build := ⟨"original-profile-build", 43⟩
  semantics := ⟨"original-semantics", 47⟩
  evidenceRules := ⟨"original-witness-rules", 53⟩
  claimScope := ⟨"original-claim-scope", 59⟩
  positiveTests := ⟨"positive-controls", 61⟩
  negativeTests := ⟨"negative-controls", 67⟩
  resourceLimits := ⟨"original-bounded-limits", 71⟩

private def application : ProfileApplication := ⟨.builtIn, producer, contract⟩
private def approval : ProfileApproval := ⟨reviewSource, reviewer, verifier, contract⟩

private def hostAuthenticates (candidate : ProfileApproval) : Bool :=
  decide (candidate.record = reviewSource ∧ candidate.reviewer = reviewer ∧
    candidate.verifier = verifier ∧ candidate.contract = contract)

theorem same_review_admits_both_profile_origins :
    (ProfileAdmission.check hostAuthenticates verifier application approval).isSome = true ∧
      (ProfileAdmission.check hostAuthenticates verifier {application with origin := .independent}
        approval).isSome = true := by
  decide +kernel

theorem same_checked_review_is_returned_for_both_origins :
    ∃ checked, ProfileAdmission.check hostAuthenticates verifier application approval = some checked ∧
      ProfileAdmission.check hostAuthenticates verifier {application with origin := .independent}
        approval = some (checked.rebindOrigin .independent) := by
  have present := same_review_admits_both_profile_origins.1
  cases accepted : ProfileAdmission.check hostAuthenticates verifier application approval with
  | none => simp [accepted] at present
  | some checked =>
    refine ⟨checked, rfl, ?_⟩
    unfold ProfileAdmission.check
    rw [dif_pos (checked.rebindOrigin .independent).admitted]

theorem changed_original_profile_semantics_refused :
    (ProfileAdmission.check hostAuthenticates verifier
      {application with contract := {contract with semantics := ⟨"substituted-semantics", 47⟩}}
      approval).isNone = true := by
  decide +kernel

theorem changed_verifier_refused :
    (ProfileAdmission.check hostAuthenticates {verifier with bytes := 30} application approval).isNone = true := by
  decide +kernel

theorem authenticated_self_review_refused :
    (ProfileAdmission.check hostAuthenticates verifier {application with producer := reviewer}
      approval).isNone = true := by
  decide +kernel

theorem missing_host_authentication_refused :
    (ProfileAdmission.check (fun _ => false) verifier application approval).isNone = true := by
  decide +kernel

theorem neither_origin_admits_each_independent_control (origin : ProfileOrigin) :
    let selected := {application with origin}
    (ProfileAdmission.check hostAuthenticates verifier
      {selected with contract := {contract with semantics := ⟨"substituted-semantics", 47⟩}}
      approval).isNone = true ∧
    (ProfileAdmission.check hostAuthenticates {verifier with bytes := 30} selected
      approval).isNone = true ∧
    (ProfileAdmission.check hostAuthenticates verifier {selected with producer := reviewer}
      approval).isNone = true ∧
    (ProfileAdmission.check (fun _ => false) verifier selected approval).isNone = true := by
  cases origin <;> decide +kernel

private def denotesBound (statement : Nat × Nat) : Prop := statement.1 ≤ statement.2

private def exactConsumer : ProofConsumerBinding (Nat × Nat) where
  consumer := contract
  request := ⟨"independent-original-request", 73⟩
  logicalFoundation := ⟨"original-logical-foundation", 79⟩
  answerSlot := ⟨"original-answer-slot", 83⟩
  target := (3, 5)

private def bindCheckedConsumer (expected supplied : ProofConsumerBinding (Nat × Nat))
    (proof : denotesBound supplied.target) :
    Option (CheckedProofConsumer denotesBound contract expected) := do
  let admitted ← ProfileAdmission.check hostAuthenticates verifier application approval
  admitted.bindProofConsumer denotesBound expected supplied proof

private theorem originalBoundProof : denotesBound exactConsumer.target := by
  change (3 : Nat) ≤ 5
  decide

theorem exact_admitted_consumer_retains_requested_bound :
    ∃ checked, bindCheckedConsumer exactConsumer exactConsumer originalBoundProof = some checked ∧
      denotesBound exactConsumer.target := by
  have present : (bindCheckedConsumer exactConsumer exactConsumer originalBoundProof).isSome = true := by
    decide +kernel
  cases result : bindCheckedConsumer exactConsumer exactConsumer originalBoundProof with
  | none => simp [result] at present
  | some checked => exact ⟨checked, rfl, checked.checked⟩

theorem original_consumer_replay_retains_every_selected_field :
    ∃ checked, bindCheckedConsumer exactConsumer exactConsumer originalBoundProof = some checked ∧
      exactConsumer.consumer = contract ∧
      exactConsumer.request = ⟨"independent-original-request", 73⟩ ∧
      exactConsumer.logicalFoundation = ⟨"original-logical-foundation", 79⟩ ∧
      exactConsumer.answerSlot = ⟨"original-answer-slot", 83⟩ ∧
      exactConsumer.target = (3, 5) ∧ (3 : Nat) ≤ 5 := by
  obtain ⟨checked, returned, _⟩ := exact_admitted_consumer_retains_requested_bound
  have bound : (ProfileAdmission.check hostAuthenticates verifier application approval).bind
      (fun admitted => admitted.bindProofConsumer denotesBound exactConsumer exactConsumer
        originalBoundProof) = some checked := returned
  obtain ⟨admitted, _, accepted⟩ := Option.bind_eq_some_iff.mp bound
  obtain ⟨sameContract, _, _, _, _, sound⟩ :=
    admitted.bindProofConsumer_exact denotesBound exactConsumer exactConsumer originalBoundProof accepted
  exact ⟨checked, returned, sameContract, rfl, rfl, rfl, rfl, sound⟩

theorem original_request_mismatch_refused :
    (bindCheckedConsumer exactConsumer
      {exactConsumer with request := ⟨"independent-original-request", 74⟩}
      originalBoundProof).isNone = true := by
  decide +kernel

theorem logical_foundation_mismatch_refused :
    (bindCheckedConsumer exactConsumer
      {exactConsumer with logicalFoundation := ⟨"alternate-logical-foundation", 79⟩}
      originalBoundProof).isNone = true := by
  decide +kernel

theorem answer_slot_mismatch_refused :
    (bindCheckedConsumer exactConsumer
      {exactConsumer with answerSlot := ⟨"original-answer-slot", 84⟩}
      originalBoundProof).isNone = true := by
  decide +kernel

private theorem alternateBoundProof :
    denotesBound ({exactConsumer with target := (3, 6)} : ProofConsumerBinding (Nat × Nat)).target := by
  change (3 : Nat) ≤ 6
  decide

theorem alternate_true_typed_target_refused :
    (bindCheckedConsumer exactConsumer {exactConsumer with target := (3, 6)}
      alternateBoundProof).isNone = true := by
  decide +kernel

theorem proof_consumer_profile_version_mismatch_refused :
    (bindCheckedConsumer exactConsumer {exactConsumer with consumer := {contract with version := "1.0.1"}}
      originalBoundProof).isNone = true := by
  decide +kernel

theorem matching_foreign_profile_version_still_refused :
    let unreviewed := {exactConsumer with consumer := {contract with version := "1.0.1"}}
    (bindCheckedConsumer unreviewed unreviewed originalBoundProof).isNone = true := by
  decide +kernel

#print axioms same_review_admits_both_profile_origins
#print axioms same_checked_review_is_returned_for_both_origins
#print axioms changed_original_profile_semantics_refused
#print axioms changed_verifier_refused
#print axioms authenticated_self_review_refused
#print axioms missing_host_authentication_refused
#print axioms neither_origin_admits_each_independent_control
#print axioms exact_admitted_consumer_retains_requested_bound
#print axioms original_consumer_replay_retains_every_selected_field
#print axioms original_request_mismatch_refused
#print axioms logical_foundation_mismatch_refused
#print axioms answer_slot_mismatch_refused
#print axioms alternate_true_typed_target_refused
#print axioms proof_consumer_profile_version_mismatch_refused
#print axioms matching_foreign_profile_version_still_refused

end GeoLean.OriginIndependentProfileFixture

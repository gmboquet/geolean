import GeoLean.General.AuthorityEffects

namespace GeoLean.PilotMethodAdmissionFixture
open GeoLean.General

private structure CellTransfer where
  sending : ℚ
  receiving : ℚ
  transferred : ℚ
  deriving DecidableEq

private def transferredMasses (transfer : CellTransfer) : ℚ × ℚ :=
  (transfer.sending - transfer.transferred, transfer.receiving + transfer.transferred)

private def applicable (target : PilotMethodTarget CellTransfer) : Prop :=
  target.scope.family = .freeSurfaceConservation ∧
    0 ≤ target.claim.receiving ∧ 0 ≤ target.claim.transferred ∧
      target.claim.transferred ≤ target.claim.sending

private def conserved (target : PilotMethodTarget CellTransfer) : Prop :=
  let masses := transferredMasses target.claim
  0 ≤ masses.1 ∧ 0 ≤ masses.2 ∧ masses.1 + masses.2 = target.claim.sending + target.claim.receiving

private theorem conservativeTransfer (target : PilotMethodTarget CellTransfer)
    (eligible : applicable target) : conserved target := by
  rcases eligible with ⟨_, receiving, flux, cap⟩
  exact ⟨sub_nonneg.mpr cap, add_nonneg receiving flux, by
    simp only [transferredMasses]
    ring⟩

private def contract : ProfileContract where
  name := "bounded-conservative-cell-transfer"
  version := "1.0.0"
  source := ⟨"discrete-transfer-source", 31⟩
  build := ⟨"discrete-transfer-build", 37⟩
  semantics := ⟨"rational-discrete-transfer", 41⟩
  evidenceRules := ⟨"flux-cap-proof-rules", 43⟩
  claimScope := ⟨"one-interior-interface", 47⟩
  positiveTests := ⟨"two-cell-reference", 53⟩
  negativeTests := ⟨"two-cell-rejection-controls", 59⟩
  resourceLimits := ⟨"two-cell-bounded-replay", 61⟩

private def verifier : SourceIndex := ⟨"selected-method-verifier", 67⟩
private def application : ProfileApplication := ⟨.independent, ⟨"method-producer", 71⟩, contract⟩
private def approval : ProfileApproval :=
  ⟨⟨"original-approval", 73⟩, ⟨"independent-method-review", 79⟩, verifier, contract⟩

private def hostAuthenticates (review : ProfileApproval) : Bool :=
  decide (review.record = approval.record ∧ review.reviewer = approval.reviewer ∧
    review.verifier = verifier ∧ review.contract = contract)

private def scope : PilotMethodScope where
  family := .freeSurfaceConservation
  regime := ⟨"one-step-free-surface-regime-v1", 83⟩
  domain := ⟨"closed-pair-interior-transfer", 89⟩
  closures := [⟨"flux-limited-interior-transfer", 97⟩]
  assumptions := [⟨"nonnegative-initial-receiver", 101⟩, ⟨"nonnegative-bounded-oriented-flux", 103⟩]

private def original : ProofConsumerBinding (PilotMethodTarget CellTransfer) where
  consumer := contract
  request := ⟨"original-two-cell-request", 107⟩
  logicalFoundation := ⟨"lean-rational-ordered-field", 109⟩
  answerSlot := ⟨"nonnegative-and-conserved", 113⟩
  target := ⟨scope, ⟨5 / 2, 1 / 2, 3 / 4⟩⟩

private def hostAuthorizes (candidate : ProfileContract) (method : PilotMethodScope) : Bool :=
  decide (candidate = contract ∧ method = scope)

private def checkMethod (isCurrent : ProfileContract → PilotMethodScope → Bool)
    (supplied : ProofConsumerBinding (PilotMethodTarget CellTransfer))
    (proof : supplied.target.satisfies applicable conserved) :
    Option (CheckedPilotMethod applicable conserved isCurrent contract original) := do
  let admitted ← ProfileAdmission.check hostAuthenticates verifier application approval
  admitted.admitPilotMethod applicable conserved isCurrent original supplied proof

private theorem originalProof : original.target.satisfies applicable conserved := by
  have eligible : applicable original.target := by
    change PilotMethodFamily.freeSurfaceConservation = .freeSurfaceConservation ∧
      (0 : ℚ) ≤ 1 / 2 ∧ (0 : ℚ) ≤ 3 / 4 ∧ (3 / 4 : ℚ) ≤ 5 / 2
    decide +kernel
  exact ⟨eligible, conservativeTransfer original.target eligible⟩

theorem original_transfer_exact_projected_masses :
    transferredMasses original.target.claim = ((7 / 4 : ℚ), (5 / 4 : ℚ)) := by
  decide +kernel

theorem admitted_transfer_keeps_applicability_and_conservation :
    ∃ checked, checkMethod hostAuthorizes original originalProof = some checked ∧
      applicable original.target ∧ conserved original.target := by
  have present : (checkMethod hostAuthorizes original originalProof).isSome = true := by
    decide +kernel
  cases result : checkMethod hostAuthorizes original originalProof with
  | none => simp [result] at present
  | some checked => exact ⟨checked, rfl, checked.proof.checked⟩

theorem original_transfer_retains_current_authority_and_exact_masses :
    ∃ checked, checkMethod hostAuthorizes original originalProof = some checked ∧
      hostAuthorizes contract original.target.scope = true ∧
      applicable original.target ∧ conserved original.target ∧
      transferredMasses original.target.claim = ((7 / 4 : ℚ), (5 / 4 : ℚ)) := by
  obtain ⟨checked, returned, _, _⟩ := admitted_transfer_keeps_applicability_and_conservation
  have bound : (ProfileAdmission.check hostAuthenticates verifier application approval).bind
      (fun admitted => admitted.admitPilotMethod applicable conserved hostAuthorizes original
        original originalProof) = some checked := returned
  obtain ⟨admitted, _, accepted⟩ := Option.bind_eq_some_iff.mp bound
  obtain ⟨current, _, _, eligible, balanced⟩ :=
    admitted.admitPilotMethod_exact applicable conserved hostAuthorizes original original
      originalProof accepted
  exact ⟨checked, returned, current, eligible, balanced, original_transfer_exact_projected_masses⟩

theorem withdrawn_scope_refused_with_same_checked_transfer :
    (checkMethod (fun _ _ => false) original originalProof).isNone = true := by
  decide +kernel

theorem changed_regime_refused :
    (checkMethod hostAuthorizes {original with target :=
      {original.target with scope := {scope with regime := ⟨"one-step-free-surface-regime-v2", 83⟩}}}
      originalProof).isNone = true := by
  decide +kernel

theorem changed_domain_refused :
    (checkMethod hostAuthorizes {original with target :=
      {original.target with scope := {scope with domain := ⟨"different-interior-interface", 89⟩}}}
      originalProof).isNone = true := by
  decide +kernel

theorem changed_closure_refused :
    (checkMethod hostAuthorizes {original with target :=
      {original.target with scope := {scope with closures := [⟨"other-transfer-closure", 97⟩]}}}
      originalProof).isNone = true := by
  decide +kernel

theorem reordered_assumption_roster_refused :
    (checkMethod hostAuthorizes {original with target :=
      {original.target with scope := {scope with assumptions := scope.assumptions.reverse}}}
      originalProof).isNone = true := by
  decide +kernel

theorem current_authority_does_not_admit_a_foreign_request :
    hostAuthorizes contract original.target.scope = true ∧
      (checkMethod hostAuthorizes {original with request := {original.request with bytes := 108}}
        originalProof).isNone = true := by
  decide +kernel

private def familyBinding (family : PilotMethodFamily) : ProofConsumerBinding (PilotMethodTarget CellTransfer) :=
  {original with target := {original.target with scope := {scope with family := family}}}

/-- Isolate the authenticated family field from applicability and scientific obligations. -/
private def checkFamily (authorized expected supplied : PilotMethodFamily) : Bool :=
  let current (candidate : ProfileContract) (method : PilotMethodScope) :=
    decide (candidate = contract ∧ method = (familyBinding authorized).target.scope)
  ((ProfileAdmission.check hostAuthenticates verifier application approval).bind fun admitted =>
    admitted.admitPilotMethod (fun _ => True) (fun _ => True) current
      (familyBinding expected) (familyBinding supplied) ⟨trivial, trivial⟩).isSome

theorem selected_chronology_and_climate_scopes_admit :
    checkFamily .stratigraphicChronology .stratigraphicChronology .stratigraphicChronology = true ∧
      checkFamily .climateEnergyBalance .climateEnergyBalance .climateEnergyBalance = true := by
  decide +kernel

theorem cross_family_proofs_rejected :
    checkFamily .stratigraphicChronology .stratigraphicChronology .climateEnergyBalance = false ∧
      checkFamily .climateEnergyBalance .climateEnergyBalance .stratigraphicChronology = false := by
  decide +kernel

theorem cross_family_approval_rejected :
    checkFamily .stratigraphicChronology .climateEnergyBalance .climateEnergyBalance = false ∧
      checkFamily .climateEnergyBalance .stratigraphicChronology .stratigraphicChronology = false := by
  decide +kernel

private def invalidTransfer : PilotMethodTarget CellTransfer :=
  {original.target with claim := {original.target.claim with transferred := 3}}

theorem excessive_flux_has_no_checked_applicability :
    ¬ invalidTransfer.satisfies applicable conserved := by
  intro certified
  have cap : (3 : ℚ) ≤ 5 / 2 := certified.1.2.2.2
  norm_num at cap

#print axioms original_transfer_exact_projected_masses
#print axioms admitted_transfer_keeps_applicability_and_conservation
#print axioms original_transfer_retains_current_authority_and_exact_masses
#print axioms withdrawn_scope_refused_with_same_checked_transfer
#print axioms changed_regime_refused
#print axioms changed_domain_refused
#print axioms changed_closure_refused
#print axioms reordered_assumption_roster_refused
#print axioms current_authority_does_not_admit_a_foreign_request
#print axioms selected_chronology_and_climate_scopes_admit
#print axioms cross_family_proofs_rejected
#print axioms cross_family_approval_rejected
#print axioms excessive_flux_has_no_checked_applicability

end GeoLean.PilotMethodAdmissionFixture

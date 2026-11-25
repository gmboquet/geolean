import GeoLean.Proof.ScientificChainSource

namespace GeoLean.Proof.ScientificChainSource

private theorem positiveDecision {proposition : Prop} [decision : Decidable proposition]
    (proved : proposition) : decision = .isTrue proved := by
  cases decision with
  | isTrue _ => rfl
  | isFalse refused => exact False.elim (refused proved)

private theorem attachedSuccess {α : Type} {parsed : Option α} {result : α}
    (decoded : parsed = some result) :
    parsed.attach = some ⟨result, decoded⟩ := by
  subst parsed
  rfl

private theorem bindKnown {α β : Type} (result : α) (next : α → Option β) :
    ((some result : Option α) >>= next) = next result := rfl

/-- A complete checked witness gives the exact result of the source and request
    binding program. The original reads and guard proofs are reused directly. -/
theorem bind_eq_some_of_checked {hash selected source request limits bits}
    (checked : Checked hash selected source request limits bits) :
    bind hash selected source request limits bits = some checked := by
  cases checked with
  | mk embedded declared claim canonical sourceRead requestRead sourcePinned requestPinned
      embeddedCanonical declaredCanonical embeddedClaimRead claimRead =>
    simp only [bind, positiveDecision requestPinned, attachedSuccess requestRead, bindKnown, Subtype.coe_mk,
      positiveDecision sourcePinned, attachedSuccess sourceRead, attachedSuccess embeddedCanonical,
      positiveDecision declaredCanonical, attachedSuccess claimRead, positiveDecision embeddedClaimRead]

#print axioms bind_eq_some_of_checked

end GeoLean.Proof.ScientificChainSource

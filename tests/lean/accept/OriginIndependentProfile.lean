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

#print axioms same_review_admits_both_profile_origins

end GeoLean.OriginIndependentProfileFixture

import GeoLean.UQ.PosteriorSource
import GeoLean.UQ.RobustSource

/-! One original-byte entry point for three distinct UQ theorem profiles.
The input request repeats the selected profile. The result retains the precise
mathematical claim and the model and artifact premises used to derive it. -/
namespace GeoLean.UQ.GuardedSource

open GeoLean.Wire

inductive Profile where
  | forwardEnclosure
  | conditionalPosterior
  | globalMomentBound
  deriving DecidableEq

structure Originals where
  source : List UInt8
  request : List UInt8
  law : List UInt8
  evidence : List UInt8
  sourceDigest : String
  lawDigest : String
  evidenceDigest : String

inductive Certificate (input : Originals) (limits : Limits) (bits : Nat) : Profile → Type where
  | forward (certificate : ForwardSource.OriginalCertificate input.source input.request input.law
      input.evidence limits bits input.sourceDigest input.lawDigest input.evidenceDigest) :
      Certificate input limits bits .forwardEnclosure
  | posterior (certificate : PosteriorSource.OriginalCertificate input.source input.request input.law
      input.evidence limits bits input.sourceDigest input.lawDigest input.evidenceDigest) :
      Certificate input limits bits .conditionalPosterior
  | robust (certificate : RobustSource.OriginalCertificate input.source input.request input.law
      input.evidence limits bits input.sourceDigest input.lawDigest input.evidenceDigest) :
      Certificate input limits bits .globalMomentBound

def replay (profile : Profile) (input : Originals) (limits : Limits) (bits : Nat) :
    Option (Certificate input limits bits profile) :=
  match profile with
  | .forwardEnclosure =>
    (ForwardSource.replay input.source input.request input.law input.evidence limits bits
      input.sourceDigest input.lawDigest input.evidenceDigest).map Certificate.forward
  | .conditionalPosterior =>
    (PosteriorSource.replay input.source input.request input.law input.evidence limits bits
      input.sourceDigest input.lawDigest input.evidenceDigest).map Certificate.posterior
  | .globalMomentBound =>
    (RobustSource.replay input.source input.request input.law input.evidence limits bits
      input.sourceDigest input.lawDigest input.evidenceDigest).map Certificate.robust

structure Scope where
  law : ForwardSource.LawArtifact
  evidenceOrigin : String
  evidenceAssumptions : List String
  surrogateBasis : String
  deriving DecidableEq

def Certificate.scope {input limits bits profile} : Certificate input limits bits profile → Scope
  | .forward c => ⟨c.law, c.push.origin, c.push.assumptions, c.packet.channels.surrogate.basis⟩
  | .posterior c => ⟨c.law, c.likelihood.origin, c.likelihood.assumptions, c.packet.channels.surrogate.basis⟩
  | .robust c => ⟨c.law, c.dual.origin, c.dual.assumptions, c.packet.channels.surrogate.basis⟩

def Certificate.declaredLaw {input limits bits profile} :
    Certificate input limits bits profile → ForwardSource.Law
  | .forward c => c.packet.law
  | .posterior c => c.packet.law
  | .robust c => c.packet.law

def Certificate.surrogate {input limits bits profile} :
    Certificate input limits bits profile → ForwardSource.Channel
  | .forward c => c.packet.channels.surrogate
  | .posterior c => c.packet.channels.surrogate
  | .robust c => c.packet.channels.surrogate

theorem Certificate.scope_sound {input limits bits profile} (c : Certificate input limits bits profile) :
    c.scope.law.family = c.declaredLaw.family ∧ c.scope.law.premises = c.declaredLaw.premises ∧
      c.declaredLaw.sourceDigest = input.lawDigest ∧ c.surrogate.Resolved ∧
      c.scope.surrogateBasis = c.surrogate.basis := by
  cases c with
  | forward c =>
    exact ⟨c.law_projection.1, c.law_projection.2, c.law_identity, c.numeric_valid.1.2.2.2.2.1, rfl⟩
  | posterior c =>
    exact ⟨c.law_projection.1, c.law_projection.2, c.law_identity, c.numeric_valid.1.2.2.2.2.1, rfl⟩
  | robust c =>
    exact ⟨c.law_projection.1, c.law_projection.2, c.law_identity, c.numeric_valid.1.2.2.2.2.1, rfl⟩

def Certificate.Claim {input limits bits profile} : Certificate input limits bits profile → Prop
  | .forward c =>
    ForwardSource.Meaning input.source input.request input.law input.evidence limits bits
      input.sourceDigest input.lawDigest input.evidenceDigest ∧ ForwardSource.PushforwardConclusion c.packet
  | .posterior c =>
    PosteriorSource.Meaning input.source input.request input.law input.evidence limits bits
      input.sourceDigest input.lawDigest input.evidenceDigest ∧ PosteriorSource.PosteriorConclusion c.packet
  | .robust c =>
    RobustSource.Meaning input.source input.request input.law input.evidence limits bits
      input.sourceDigest input.lawDigest input.evidenceDigest ∧
      RobustSource.PrimalDualConclusion c.packet ∧ RobustSource.FeasibleValueAttained c.packet ∧
      RobustSource.GlobalUpper c.packet (c.packet.profile.dualBound : ℝ) ∧
      RobustSource.GlobalUpper c.packet (c.claim.endToEndUpper : ℝ)

theorem Certificate.sound {input limits bits profile} (c : Certificate input limits bits profile) : c.Claim := by
  cases c with
  | forward c => exact c.sound
  | posterior c => exact c.sound
  | robust c => exact c.global_bounds

/-- A verifier-selected request can be refused when its original inputs fail
any necessary guard. The positive result names the exact checked scope. -/
theorem selected_sound {profile input limits bits scope}
    (selected : (replay profile input limits bits).map Certificate.scope = some scope) :
    ∃ c, replay profile input limits bits = some c ∧ c.scope = scope ∧ c.Claim := by
  obtain ⟨c, identified, exactScope⟩ := Option.map_eq_some_iff.mp selected
  exact ⟨c, identified, exactScope, c.sound⟩

/-- The selected receipt carries the law and resolved surrogate channel
of the same certificate that proves its profile-specific claim. -/
theorem selected_scope_authority {profile input limits bits scope}
    (selected : (replay profile input limits bits).map Certificate.scope = some scope) :
    ∃ c, replay profile input limits bits = some c ∧ c.scope = scope ∧ c.Claim ∧
      scope.law.family = c.declaredLaw.family ∧ scope.law.premises = c.declaredLaw.premises ∧
      c.declaredLaw.sourceDigest = input.lawDigest ∧ c.surrogate.Resolved ∧
      scope.surrogateBasis = c.surrogate.basis := by
  obtain ⟨c, identified, rfl, claim⟩ := selected_sound selected
  exact ⟨c, identified, rfl, claim, c.scope_sound⟩

#print axioms Certificate.scope_sound
#print axioms Certificate.sound
#print axioms selected_sound
#print axioms selected_scope_authority

end GeoLean.UQ.GuardedSource

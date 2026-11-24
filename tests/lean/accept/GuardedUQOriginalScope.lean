import GeoLean.UQ.GuardedSource

namespace GeoLean.GuardedUQOriginalScopeFixture

open GeoLean.UQ.GuardedSource

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

private def raw (text : String) : List UInt8 := text.toUTF8.data.toList

private def originals : Originals :=
  ⟨raw (include_str "../../fixtures/continuous_uq/posterior-source.json"),
    raw (include_str "../../fixtures/continuous_uq/posterior-request.json"),
    raw (include_str "../../fixtures/continuous_uq/input-law.json"),
    raw (include_str "../../fixtures/continuous_uq/likelihood.json"),
    "sha256:8fb5458f158edff8ccedc2931fda384a9b9f3a95e48e1e5bbb943ef5663f17b9",
    "sha256:cb86cb0b9ce6f865f6f4dfa07495af604d04f66172e586fbec24dd3c93dcd91c",
    "sha256:b6aa3a0c4bf7e801b874003fcf336b63a5ce40aa9bbe52ca8d74542e2a722d90"⟩

private def selected := replay .conditionalPosterior originals {} 256

private def expectedScope : Scope :=
  ⟨⟨"synthetic-fixture", ["uniform-unit-prior"], "continuous-nonfinite/v1", ["uniform-unit-prior"]⟩,
    "synthetic-fixture", ["uniform-affine-integral-reference"], "fixture-exact-error"⟩

theorem original_scope_checks : selected.map Certificate.scope = some expectedScope := by
  decide +kernel

theorem original_posterior_authority :
    ∃ c, selected = some c ∧ c.scope = expectedScope ∧ c.Claim ∧
      c.declaredLaw.family = "continuous-nonfinite/v1" ∧
      c.declaredLaw.premises = ["uniform-unit-prior"] ∧ c.declaredLaw.sourceDigest = originals.lawDigest ∧
      c.surrogate.Resolved ∧ c.surrogate.basis = "fixture-exact-error" := by
  obtain ⟨c, replayed, scopeMatches, claim, family, premises, digest, surrogate, basis⟩ :=
    selected_scope_authority original_scope_checks
  exact ⟨c, replayed, scopeMatches, claim, family.symm, premises.symm, digest, surrogate, basis.symm⟩

#print axioms original_scope_checks
#print axioms original_posterior_authority

end GeoLean.GuardedUQOriginalScopeFixture

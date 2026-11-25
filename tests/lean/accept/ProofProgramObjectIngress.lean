import GeoLean.Language.ProofProgram

namespace GeoLean.ProofProgramObjectIngressFixture

open GeoLean.Wire GeoLean.Wire.Canonical

private def bytes (text : String) := text.toUTF8.data.toList
private def original : Value := .object [("z", .integer 1), ("A", .bool true)]
private def originalLimits : Limits := {bytes := 32, depth := 4, nodes := 12}
private def canonical := bytes r#"{"A":true,"z":1}"#

theorem same_limits_preserve_both_original_domains :
    ∃ reopened : CheckedSource canonical originalLimits,
      checkSource canonical originalLimits = .ok reopened ∧
      reopened.value = .object [("A", .bool true), ("z", .integer 1)] ∧
      reopened.canonical = canonical ∧
      reopened.preimage .geoLeanCoreV02 = bytes "geolean-core/0.2" ++ [0] ++ canonical ∧
      reopened.preimage .sciCertCoreV02 = bytes "scicert-core/0.2" ++ [0] ++ canonical ∧
      reopened.preimage .geoLeanCoreV02 ≠ reopened.preimage .sciCertCoreV02 := by
  have keyed : WellKeyed original :=
    .object (by decide) (.cons "z" (.integer 1) (.cons "A" (.bool true) .nil))
  have encoded : canonicalEncodeFast original originalLimits = .ok canonical := rfl
  obtain ⟨reopened, read, value, output, preimage, domain⟩ :=
    GeoLean.Language.ProofProgram.object_ingress_preserves_preimages keyed encoded
  refine ⟨reopened, read, value, output, preimage _, preimage _, ?_⟩
  intro equal
  have wrong := (domain .geoLeanCoreV02 .sciCertCoreV02).mp
    (equal.trans (preimage .sciCertCoreV02))
  cases wrong

private def reopen (limits : Limits) := (checkSource canonical limits).map (·.canonical)

theorem original_byte_bound_agrees_at_boundary :
    canonicalEncodeFast original {originalLimits with bytes := 15} = .error (.decoding .byteLimit) ∧
    reopen {originalLimits with bytes := 15} = .error .byteLimit ∧
    canonicalEncodeFast original {originalLimits with bytes := 16} = .ok canonical ∧
    reopen {originalLimits with bytes := 16} = .ok canonical :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem original_node_bound_agrees_at_boundary :
    canonicalEncodeFast original {originalLimits with nodes := 2} = .error (.decoding .nodeLimit) ∧
    reopen {originalLimits with nodes := 2} = .error .nodeLimit ∧
    canonicalEncodeFast original {originalLimits with nodes := 4} = .error (.decoding .nodeLimit) ∧
    reopen {originalLimits with nodes := 4} = .error .nodeLimit ∧
    canonicalEncodeFast original {originalLimits with nodes := 5} = .ok canonical ∧
    reopen {originalLimits with nodes := 5} = .ok canonical :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms same_limits_preserve_both_original_domains
#print axioms original_byte_bound_agrees_at_boundary
#print axioms original_node_bound_agrees_at_boundary

end GeoLean.ProofProgramObjectIngressFixture

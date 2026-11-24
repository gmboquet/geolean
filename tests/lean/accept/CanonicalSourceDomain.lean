import GeoLean.Wire.CanonicalSource

namespace GeoLean.CanonicalSourceDomainFixture

open GeoLean.Wire GeoLean.Wire.Canonical

private def bytes (text : String) := text.toUTF8.data.toList

private def leftInput := bytes (include_str "../../fixtures/canonical_source/domain-left.json")
private def rightInput := bytes (include_str "../../fixtures/canonical_source/domain-right.json")
private def expected := bytes r#"{"A":[1,false],"z":"A"}"#

private def leftLimits : Limits := {bytes := 64, depth := 4, nodes := 16}
private def rightLimits : Limits := {bytes := 32, depth := 3, nodes := 12}

private def compare (left right : DigestDomain) : Option (Bool × Bool) := do
  let first ← (checkSource leftInput leftLimits).toOption
  let second ← (checkSource rightInput rightLimits).toOption
  return ((first.canonical == expected) && (second.canonical == expected),
    first.preimage left == second.preimage right)

theorem same_geolean_domain_retains_meaning : compare .geoLeanCoreV02 .geoLeanCoreV02 = some (true, true) :=
  by decide +kernel

theorem same_legacy_domain_retains_meaning : compare .sciCertCoreV02 .sciCertCoreV02 = some (true, true) :=
  by decide +kernel

#print axioms same_geolean_domain_retains_meaning
#print axioms same_legacy_domain_retains_meaning

end GeoLean.CanonicalSourceDomainFixture

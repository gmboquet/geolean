import GeoLean.General.AuthorityEffects

namespace GeoLean.ScientificTransportFixture

open GeoLean.General

private def registered : ScientificTransportScope where
  unit := ⟨"sha256:ef07b146bc02d139bc1c0575409f95fd664c29fe761988ae583296e163ecb438", 30⟩
  dimension := GeoLean.length
  model := ⟨"sha256:55fc1543e64bd459d48e2c63477e5a5e0f821ae54eead79eedbdaca449e67a0a", 24⟩
  law := ⟨"sha256:8ebd40ebde52084176d3b1c0fab04e3b3ba6477f30b89421c74c756096839183", 32⟩
  world := ⟨"sha256:620cba14ef0b24e87e66151d339c4358ee5f2066439a2409a36a712081e62e57", 24⟩
  conditioning := ⟨"sha256:b225c6b7833e7517aaa9ce7d0044588b6c46607fb582e11f4a73ebe8d373d0ea", 29⟩
  authority := ⟨⟨"sha256:62f2c88d02dcdf4580f6815db6287d824635153963ea51ac40d7a93e62aff8b4", 29⟩,
    .empirical, false, [⟨"sha256:debe046ab19095b6afc762eb36b9fd99cb97b13379dc52af016988d9bc34da26", 28⟩]⟩

private def source : ScientificTransportReceipt := ⟨registered, ⟨1 / 20, 1 / 4⟩⟩
private def destination : ScientificTransportReceipt := ⟨registered, ⟨1 / 16, 3 / 8⟩⟩
private def approved : ScientificTransportBounds := ⟨1 / 10, 1 / 2⟩

theorem scoped_transport_accepts_conservative_bounds :
    source.check destination approved = true := by decide +kernel

theorem checked_transport_preserves_scope_and_established_bounds :
    destination.scope = source.scope ∧ destination.scope.authority.Valid ∧
      ((1 / 50 : ℚ) ≤ destination.bounds.failure ∧ destination.bounds.failure ≤ approved.failure) ∧
      ((1 / 8 : ℚ) ≤ destination.bounds.error ∧ destination.bounds.error ≤ approved.error) :=
  ScientificTransportReceipt.check_preserves_claim scoped_transport_accepts_conservative_bounds
    (by decide +kernel) (by decide +kernel)

theorem transport_at_exact_approved_caps_is_admitted :
    source.check {destination with bounds := approved} approved = true := by decide +kernel

private def foreignPin : SourceIndex :=
  ⟨"sha256:4eca656a2aa6747c9a7090a79c12349b5e6c2e47223fce9ecd8aec1a1f55525b", 28⟩

theorem scope_substitutions_refused :
    ([{registered with unit := foreignPin}, {registered with dimension := GeoLean.time},
      {registered with model := foreignPin}, {registered with law := foreignPin},
      {registered with world := foreignPin}, {registered with conditioning := foreignPin},
      {registered with authority := {registered.authority with conclusion := foreignPin}},
      {registered with authority := {registered.authority with authority := .review}},
      {registered with authority := {registered.authority with empiricalPremises := []}}] :
        List ScientificTransportScope).all (fun scope =>
          !source.check {destination with scope := scope} approved) = true := by decide +kernel

theorem invalid_empirical_authority_refused_in_matching_scope :
    ([{registered.authority with authority := .mathematical},
      {registered.authority with unconditionalPhysical := true}] : List AuthorityReceipt).all
      (fun authority =>
        let scope := {registered with authority := authority}
        !ScientificTransportReceipt.check {source with scope := scope}
          {destination with scope := scope} approved) = true := by decide +kernel

theorem tightened_bounds_refused :
    source.check {destination with bounds := {destination.bounds with failure := 1 / 25}} approved = false ∧
    source.check {destination with bounds := {destination.bounds with error := 1 / 5}} approved = false := by
  decide +kernel

theorem over_cap_bounds_refused :
    source.check {destination with bounds := {destination.bounds with failure := 1 / 9}} approved = false ∧
    source.check {destination with bounds := {destination.bounds with error := 5 / 8}} approved = false := by
  decide +kernel

theorem invalid_numeric_domains_refused :
    ScientificTransportReceipt.check {source with bounds := {source.bounds with failure := -1 / 20}}
      destination approved = false ∧
    ScientificTransportReceipt.check {source with bounds := {source.bounds with error := -1 / 4}}
      destination approved = false ∧
    source.check destination {approved with failure := 2} = false := by decide +kernel

#print axioms scoped_transport_accepts_conservative_bounds
#print axioms checked_transport_preserves_scope_and_established_bounds
#print axioms transport_at_exact_approved_caps_is_admitted
#print axioms scope_substitutions_refused
#print axioms invalid_empirical_authority_refused_in_matching_scope
#print axioms tightened_bounds_refused
#print axioms over_cap_bounds_refused
#print axioms invalid_numeric_domains_refused

end GeoLean.ScientificTransportFixture

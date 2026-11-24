import GeoLean.Historical.IdentificationWarrant
import GeoLean.General.AuthorityEffects
import Mathlib.Tactic.Eval

namespace IdentificationWarrantFixture

open GeoLean.Historical.IdentificationSource GeoLean.Historical.IdentificationWarrant
open GeoLean.Wire

set_option maxRecDepth 100000
set_option maxHeartbeats 24000000

private def originalText : String := include_str "../../fixtures/historical-identification-continuous.json"

private def bytes (source : String) : List UInt8 := source.toUTF8.data.toList

private def distinguishedClaim : String := r#""retained_worlds": [
      "climate-forcing"
    ],
    "identified_target_enclosure": {
      "lower": "4/1",
      "upper": "4/1"
    },
    "mechanism_selection": "model-conditional-mechanism/v1",
    "target_identification": "point-model-conditional/v1""#

private def indistinguishableText : String :=
  eval% (originalText.replace r#""predicted_value": "0/1","# r#""predicted_value": "1/20","#)

-- Evaluate the fixed byte edits during elaboration. Kernel reduction alone
-- checks the resulting literal documents and their scientific claims.
private def setText : String := eval% (indistinguishableText.replace distinguishedClaim r#""retained_worlds": [
      "climate-forcing", "preservation-shift"
    ],
    "identified_target_enclosure": {"lower": "3/1", "upper": "4/1"},
    "mechanism_selection": "abstain",
    "target_identification": "set-model-conditional/v1""#)

private def emptyText : String := eval% (
  (originalText.replace r#""observed_value": "1/20""# r#""observed_value": "1/1""#).replace
    distinguishedClaim r#""retained_worlds": [],
    "identified_target_enclosure": null,
    "mechanism_selection": "empty-world-class",
    "target_identification": "empty-world-class""#)

private def reusedFitText : String := eval% (originalText.replace biologicalDigest generalDigest)
private def overclaimText : String := eval% (originalText.replace "not-established" "established-from-aligned-curves")

private def baseline : List String := [climateId, preservationId]
private def pointClaim : Claim := ⟨baseline, [climateId], some ⟨4, 4⟩, .modelConditional, .pointModelConditional⟩
private def setClaim : Claim := ⟨baseline, baseline, some ⟨3, 4⟩, .abstain, .setModelConditional⟩
private def emptyClaim : Claim := ⟨baseline, [], none, .emptyWorldClass, .emptyWorldClass⟩

private def custodyLimits : Limits := ⟨16384, 64, 10000, 1024⟩
private def original := replay (bytes originalText) custodyLimits
private def ambiguous := replay (bytes setText) custodyLimits
private def empty := replay (bytes emptyText) custodyLimits

theorem original_point_result :
    original.map (fun packet => (packet.claim, packet.preservation.id)) = some (pointClaim, preservationId) := by
  decide +kernel
theorem ambiguous_set_result : ambiguous.map Packet.claim = some setClaim := by decide +kernel
theorem empty_world_result : empty.map Packet.claim = some emptyClaim := by decide +kernel

theorem original_point_warrant :
    ∃ packet, original = some packet ∧ IdentifiedValues packet 4 ∧
      (∀ value, IdentifiedValues packet value → value = 4) ∧
      (¬ CommonReading packet.preservation.temperaturePrediction packet.temperature.observed ∨
        ¬ CommonReading packet.preservation.biologicalPrediction packet.biological.observed) := by
  obtain ⟨packet, selected, report⟩ := Option.map_eq_some_iff.mp original_point_result
  have claim : packet.claim = pointClaim := congrArg Prod.fst report
  have excludedId : packet.preservation.id = preservationId := congrArg Prod.snd report
  have sound := (replay_sound selected).2
  have warrant := sound.target
  rw [claim] at warrant
  have excluded : packet.preservation.id ∉ packet.claim.retainedWorlds := by
    rw [claim, excludedId]
    decide
  exact ⟨packet, selected, (sound.identifiedValues _).mp warrant.2.realized,
    fun value valid => warrant.2.unique value ((sound.identifiedValues _).mpr valid),
    sound.excluded_has_conflict (Or.inr rfl) excluded⟩

theorem ambiguous_set_warrant :
    ∃ packet, ambiguous = some packet ∧ packet.claim.mechanismSelection = .abstain ∧
      IdentifiedValues packet 3 ∧ IdentifiedValues packet 4 ∧
      ∀ value, IdentifiedValues packet value → Contains ⟨3, 4⟩ value := by
  obtain ⟨packet, selected, claim⟩ := Option.map_eq_some_iff.mp ambiguous_set_result
  have sound := (replay_sound selected).2
  have warrant := sound.target
  rw [claim] at warrant
  refine ⟨packet, selected, by rw [claim]; rfl, (sound.identifiedValues _).mp warrant.2.1,
    (sound.identifiedValues _).mp warrant.2.2.1, ?_⟩
  exact fun value actual => warrant.2.2.2 value ((sound.identifiedValues _).mpr actual)

theorem original_point_authority :
    ∃ packet, original = some packet ∧
      (GeoLean.General.Identification.point (4 : ℚ)
        "IdentificationWarrantFixture.original_point_warrant").Valid (IdentifiedValues packet) := by
  obtain ⟨packet, replayed, realized, unique, _⟩ := original_point_warrant
  exact ⟨packet, replayed, GeoLean.General.Identification.point_valid_iff.mpr ⟨realized, unique⟩⟩

theorem ambiguous_set_authority :
    ∃ packet, ambiguous = some packet ∧
      ∃ set : GeoLean.General.IdentifiedSet ℚ,
        (GeoLean.General.Identification.partiallyIdentified set).Valid (IdentifiedValues packet) ∧
          set.values 3 ∧ set.values 4 := by
  obtain ⟨packet, replayed, _, lower, upper, _⟩ := ambiguous_set_warrant
  exact ⟨packet, replayed, ⟨IdentifiedValues packet, ⟨3, lower⟩⟩, fun _ => Iff.rfl, lower, upper⟩

theorem empty_world_has_no_warrant :
    ∃ packet, empty = some packet ∧ ¬ ∃ value, IdentifiedValues packet value := by
  obtain ⟨packet, selected, claim⟩ := Option.map_eq_some_iff.mp empty_world_result
  have sound := (replay_sound selected).2
  have warrant := sound.target
  rw [claim] at warrant
  exact ⟨packet, selected, fun ⟨value, actual⟩ => warrant ⟨value, (sound.identifiedValues _).mpr actual⟩⟩

theorem unsupported_point_refused :
    (replay (bytes indistinguishableText) custodyLimits).isNone = true := by decide +kernel

theorem point_authority_refused_when_both_worlds_realize_targets :
    (replay (bytes indistinguishableText) custodyLimits).isNone = true ∧
      ∃ packet, ambiguous = some packet ∧
        ∀ (value : ℚ) (warrant : String),
          ¬ (GeoLean.General.Identification.point value warrant).Valid (IdentifiedValues packet) := by
  obtain ⟨packet, replayed, _, lower, upper, _⟩ := ambiguous_set_warrant
  refine ⟨unsupported_point_refused, packet, replayed, fun _ _ valid => ?_⟩
  have restricted := GeoLean.General.Identification.nonunique_requires_set_or_unresolved
    valid lower upper (by decide)
  rcases restricted with impossible | ⟨_, impossible⟩ <;> cases impossible

theorem reused_fit_source_refused :
    (replay (bytes reusedFitText) custodyLimits).isNone = true := by
  decide +kernel

theorem causal_overclaim_refused :
    (replay (bytes overclaimText) custodyLimits).isNone = true := by decide +kernel

#print axioms original_point_result
#print axioms ambiguous_set_result
#print axioms empty_world_result
#print axioms original_point_warrant
#print axioms ambiguous_set_warrant
#print axioms original_point_authority
#print axioms ambiguous_set_authority
#print axioms empty_world_has_no_warrant
#print axioms unsupported_point_refused
#print axioms point_authority_refused_when_both_worlds_realize_targets
#print axioms reused_fit_source_refused
#print axioms causal_overclaim_refused

end IdentificationWarrantFixture

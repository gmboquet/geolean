import GeoLean.RecordedRun

namespace GeoLean.PilotCrossCampaignCreditFixture

open GeoLean.RecordedRun GeoLean.RecordedRun.FixedCampaign

private def original : List UInt8 :=
  (include_str "../../fixtures/fixed_campaign_lineage/completed_failed_aborted.json").toUTF8.data.toList

private def selectedCredits (protectedSources : List String) : Option (Finset String) :=
  (replayProtected original).toOption.map fun campaign =>
    protectedPilotRewards campaign protectedSources []

private def originalProtectedSources : List String := ["source2"]

theorem unrelated_confirmation_preserves_fit_credit :
    selectedCredits originalProtectedSources = some {"reward0"} := by decide +kernel

theorem shared_confirmation_source_excludes_fit_credit :
    selectedCredits (originalProtectedSources ++ ["source0"]) = some ∅ := by decide +kernel

#print axioms unrelated_confirmation_preserves_fit_credit
#print axioms shared_confirmation_source_excludes_fit_credit

end GeoLean.PilotCrossCampaignCreditFixture

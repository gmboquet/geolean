import GeoLean.RecordedRun

namespace GeoLean.ScheduledRecorderFixture

open GeoLean.RecordedRun GeoLean.RecordedRun.FixedCampaign

set_option maxRecDepth 10000

private def projection : List UInt8 :=
  (include_str "../../fixtures/fixed_campaign_lineage/completed_failed_aborted.json").toUTF8.data.toList

private def limits : Wire.Limits := { bytes := 8192, depth := 8, nodes := 256 }

theorem exact_scheduled_outcomes :
    (replay projection limits).map (fun campaign =>
      (campaign.header.sampleSize, campaign.rows.map fun row => (row.sample.index, row.outcome.status))) =
      some (3, [(0, .completed), (1, .failed), (2, .aborted)]) := by
  decide +kernel

theorem every_scheduled_outcome_accounted :
    ∃ campaign, replay projection limits = some campaign ∧
      ∀ index < campaign.header.sampleSize,
        (∃! row, row ∈ campaign.rows ∧ row.sample.index = index) ∧
          ∀ row ∈ campaign.rows, row.sample.index = index →
            row.Bound campaign.header ∧ row.InOrder campaign.header := by
  have present : (replay projection limits).isSome := by
    simpa using congrArg Option.isSome exact_scheduled_outcomes
  obtain ⟨campaign, accepted⟩ := Option.isSome_iff_exists.mp present
  exact ⟨campaign, accepted, fun _ scheduled => replay_accounts_for_each_scheduled_slot accepted scheduled⟩

#print axioms exact_scheduled_outcomes
#print axioms every_scheduled_outcome_accounted

end GeoLean.ScheduledRecorderFixture

import GeoLean.RecordedRun.FixedCampaign

namespace GeoLean.ScheduledRecorderMissingOutcomeFixture

open GeoLean.RecordedRun.FixedCampaign

set_option maxRecDepth 10000

private def projection : List UInt8 :=
  (include_str "../../fixtures/fixed_campaign_lineage/omitted_failed_slot.json").toUTF8.data.toList

private def limits : Wire.Limits := { bytes := 8192, depth := 8, nodes := 256 }

theorem incomplete_projection_decodes :
    (Wire.Fields.decodeBytes decodeCampaign projection limits).map (fun campaign =>
      (campaign.header.sampleSize, campaign.rows.map fun row => (row.sample.index, row.outcome.status))) =
      some (3, [(0, .completed), (2, .aborted)]) := by
  decide +kernel

theorem omitted_failed_slot_refused : replay projection limits = none := by
  apply Option.isNone_iff_eq_none.mp
  decide +kernel

#print axioms incomplete_projection_decodes
#print axioms omitted_failed_slot_refused

end GeoLean.ScheduledRecorderMissingOutcomeFixture

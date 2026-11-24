import GeoLean.RecordedRun.FixedCampaign

namespace GeoLean.ProtectedCampaignAliasFixture

open GeoLean.RecordedRun.FixedCampaign GeoLean.Wire

set_option maxRecDepth 10000

private def original : List UInt8 :=
  (include_str "../../fixtures/fixed_campaign_lineage/derived-confirmation-alias.json").toUTF8.data.toList

private def limits : Limits := { bytes := 8192, depth := 8, nodes := 256 }

theorem altered_confirmation_alias_decodes :
    (Fields.decodeBytes decodeCampaign original limits).map
      (fun campaign => campaign.rows.map fun row => row.exposure.parents) =
      some [[], [], ["source0"]] := by
  decide +kernel

private def projectionRefusal : Bool :=
  match replayProtected original limits with
  | .error .projection => true
  | _ => false

theorem protected_replay_refuses_derived_confirmation_alias : projectionRefusal = true := by
  decide +kernel

#print axioms altered_confirmation_alias_decodes
#print axioms protected_replay_refuses_derived_confirmation_alias

end GeoLean.ProtectedCampaignAliasFixture

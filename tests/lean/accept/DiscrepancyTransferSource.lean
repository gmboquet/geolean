import GeoLean.Validation.DiscrepancyTransferSource

namespace GeoLean.DiscrepancyTransferFixture

open GeoLean.General (SourceIndex)
open GeoLean.Wire (Limits)
open GeoLean.Validation
open SharedBiasOriginals (Document)
open DiscrepancyTransferRequest (Request EvidencePins)
open DiscrepancyTransferSource (Context EvidenceDocuments Originals Pins)
open DiscrepancyScope (Profile)
open DiscrepancyTransferDocument (SelectedObservation)

private def raw (text : String) := text.toUTF8.data.toList
private def limits : Limits := {bytes := 65536}

private def candidate : Document :=
  ⟨raw (include_str "../../fixtures/discrepancy_transfer/original/context/candidate.json"), ⟨"sha256:b42907a487289063ac7abfbe2875e6c5830110d1bb83cf00831d973d82ae08f7", 90⟩⟩

private def quantity : Document :=
  ⟨raw (include_str "../../fixtures/discrepancy_transfer/original/context/stock-anomaly.json"), ⟨"sha256:bd78e4d5906d9744cc2cb6e73f91c5d4c0a32fcbcb3678711099c16eccc7a12f", 93⟩⟩

private def unit : Document :=
  ⟨raw (include_str "../../fixtures/discrepancy_transfer/original/context/kilogram.json"), ⟨"sha256:a4bd42d38cd790b619c0480c67192e6b414d5f883d31d274f4c9139744e5964a", 84⟩⟩

private def spatial : Document :=
  ⟨raw (include_str "../../fixtures/discrepancy_transfer/original/context/metric-local-grid.json"), ⟨"sha256:b5cfccb6159c1fac3997567aa95c0bdd649c879631692a90dc9d0ca0eeffacf0", 102⟩⟩

private def clock : Document :=
  ⟨raw (include_str "../../fixtures/discrepancy_transfer/original/context/relative-hour.json"), ⟨"sha256:93a917bbaf001ba28ffed9b5b38d0d299def64978bdb2e3d50e87c535ccb4ffd", 95⟩⟩

private def fine : Document :=
  ⟨raw (include_str "../../fixtures/discrepancy_transfer/original/context/fine-operator.json"), ⟨"sha256:be9ab048dd963ef59b87eb77a4d230d6a54fcdd372407494509ce217bcfbdc15", 96⟩⟩

private def coarse : Document :=
  ⟨raw (include_str "../../fixtures/discrepancy_transfer/original/context/coarse-operator.json"), ⟨"sha256:b7196f5d94eddfd04ec783056b7dff4f58d6034bbfb580d3ce3a550ad40ed363", 98⟩⟩

private def commonQuantity : DiscrepancyScope.Quantity :=
  ⟨quantity.measured, unit.measured, spatial.measured, clock.measured⟩

private def context (aggregate : Bool) : Context :=
  ⟨candidate, quantity, unit, spatial, clock, if aggregate then [fine, coarse] else [fine]⟩

private def anchorProfile : Profile :=
  ⟨⟨⟨(0 / 1), (1 / 1)⟩, ⟨(0 / 1), (1 / 1)⟩, ⟨(0 / 1), (10 / 1)⟩⟩, ⟨(1 / 1), (1 / 1), (1 / 1), fine.measured⟩, "ordinary"⟩

private def observedAnchorProfile : Profile :=
  ⟨⟨⟨(0 / 1), (3 / 1)⟩, ⟨(0 / 1), (1 / 1)⟩, ⟨(0 / 1), (10 / 1)⟩⟩, ⟨(1 / 1), (1 / 1), (1 / 1), fine.measured⟩, "ordinary"⟩

private def ordinaryTargetProfile : Profile :=
  ⟨⟨⟨(1 / 1), (2 / 1)⟩, ⟨(0 / 1), (1 / 1)⟩, ⟨(0 / 1), (10 / 1)⟩⟩, ⟨(1 / 1), (1 / 1), (1 / 1), fine.measured⟩, "ordinary"⟩

private def targetProfile : Profile :=
  ⟨⟨⟨(5 / 1), (6 / 1)⟩, ⟨(0 / 1), (1 / 1)⟩, ⟨(0 / 1), (10 / 1)⟩⟩, ⟨(2 / 1), (2 / 1), (2 / 1), coarse.measured⟩, "rare"⟩

private def observedRareProfile : Profile :=
  ⟨⟨⟨(5 / 1), (6 / 1)⟩, ⟨(0 / 1), (1 / 1)⟩, ⟨(0 / 1), (10 / 1)⟩⟩, ⟨(1 / 1), (1 / 1), (1 / 1), fine.measured⟩, "rare"⟩

private def ordinaryObservation : EvidenceDocuments :=
  ⟨⟨raw (include_str "../../fixtures/discrepancy_transfer/original/observations/ordinary-footprint.json"), ⟨"sha256:eebb8949ee1616b495b8887b0da9bdc745810415a02e3fcc6ad9c11f9b1034aa", 904⟩⟩,
    ⟨raw (include_str "../../fixtures/discrepancy_transfer/original/observations/ordinary-footprint-evidence.json"), ⟨"sha256:7c8cb081ae992568e7de6f7a00f1904c7f687d6eba92e3a0953a184f015c03f3", 382⟩⟩⟩

private def rareObservation : EvidenceDocuments :=
  ⟨⟨raw (include_str "../../fixtures/discrepancy_transfer/original/observations/rare-fine-only.json"), ⟨"sha256:08cbe3586d43209181f5d32c666591096fee8dc36a97266c2b296d956510dfc5", 900⟩⟩,
    ⟨raw (include_str "../../fixtures/discrepancy_transfer/original/observations/rare-fine-only-evidence.json"), ⟨"sha256:d66e63bcf7002795fddeaf06be4e21d60c4380a6436f606a6e7b4fee35439e93", 374⟩⟩⟩

private def observed : List SelectedObservation :=
  [⟨commonQuantity, ⟨observedAnchorProfile, ordinaryObservation.declaration.measured⟩, ordinaryObservation.evidence.measured⟩,
    ⟨commonQuantity, ⟨observedRareProfile, rareObservation.declaration.measured⟩, rareObservation.evidence.measured⟩]

private def selectEvidence (original : EvidenceDocuments) : EvidencePins :=
  ⟨original.declaration.measured, original.evidence.measured⟩

private def anchorWarrant : EvidenceDocuments :=
  ⟨⟨raw (include_str "../../fixtures/discrepancy_transfer/original/warrants/anchor.json"), ⟨"sha256:69fa7b86606dc3f7e8baebd2ffb922dc5e2e12a96885d2f386461ecc1ad5884a", 1350⟩⟩,
    ⟨raw (include_str "../../fixtures/discrepancy_transfer/original/warrants/anchor-evidence.json"), ⟨"sha256:779db39ea7a019eee1c9f1e8abfc6cdc48614a45836fb9b1b5b9993e42e4be76", 707⟩⟩⟩

private def locationWarrant : EvidenceDocuments :=
  ⟨⟨raw (include_str "../../fixtures/discrepancy_transfer/original/warrants/location.json"), ⟨"sha256:3c0e64bce79ad5d59b705dcc7572127037f5c395353a766ac3060f00647e650a", 1348⟩⟩,
    ⟨raw (include_str "../../fixtures/discrepancy_transfer/original/warrants/location-evidence.json"), ⟨"sha256:739c351095fd1b3c8c17191462b87db0cd55e6c5420c968db16acfd9384b0baa", 707⟩⟩⟩

private def scaleWarrant : EvidenceDocuments :=
  ⟨⟨raw (include_str "../../fixtures/discrepancy_transfer/original/warrants/scale.json"), ⟨"sha256:e8e3a1c6a9d33b806301654ba561dc0fca07af682c3a815228e66f18dc5541cc", 1348⟩⟩,
    ⟨raw (include_str "../../fixtures/discrepancy_transfer/original/warrants/scale-evidence.json"), ⟨"sha256:54b707ed527f7a3474daa7ac8780c83d0527d5919ba466bf2365ae847f1a102c", 704⟩⟩⟩

private def regimeWarrant : EvidenceDocuments :=
  ⟨⟨raw (include_str "../../fixtures/discrepancy_transfer/original/warrants/regime.json"), ⟨"sha256:bc17126a19f8e2406d47a7b53c7e83bea2a0e15dceede31c6841d946ea0ffec8", 1347⟩⟩,
    ⟨raw (include_str "../../fixtures/discrepancy_transfer/original/warrants/regime-evidence.json"), ⟨"sha256:4c6287cd818dbbf87a43cf022662a3fbd776064147f4d587300fa196718faaae", 704⟩⟩⟩

private def observedLocationWarrant : EvidenceDocuments :=
  ⟨⟨raw (include_str "../../fixtures/discrepancy_transfer/original/warrants/interior-location.json"), ⟨"sha256:585918ca910169b5d21365819c2282e715650d9a6328eb39eaa8484aa62ec0a1", 1352⟩⟩,
    ⟨raw (include_str "../../fixtures/discrepancy_transfer/original/warrants/interior-location-evidence.json"), ⟨"sha256:92109a90e0533acdf7901282efcd66e6c33ba91362001ee008a44b1486528049", 720⟩⟩⟩

private def transferSelection : Request :=
  ⟨candidate.measured, commonQuantity, anchorProfile, targetProfile, observed,
    ⟨selectEvidence anchorWarrant, some (selectEvidence locationWarrant), some (selectEvidence scaleWarrant), some (selectEvidence regimeWarrant)⟩,
    ⟨(1 / 5), (1 / 10), (3 / 10), (3 / 5)⟩, (6 / 5)⟩

private def transferInput : Originals :=
  ⟨⟨raw (include_str "../../fixtures/discrepancy_transfer/transfer/request.json"), ⟨"sha256:9c31cc53a96f5ea9a64057da310e2b10c30efa76191a2f4dc2fcecf9a5fb6de2", 3269⟩⟩,
    ⟨raw (include_str "../../fixtures/discrepancy_transfer/transfer/report.json"), ⟨"sha256:5ab5a71ece7c3b30dd774137b5a1014616b851610c71cd208de1eb82f346d9af", 282⟩⟩,
    context true, [ordinaryObservation, rareObservation], ⟨anchorWarrant, some locationWarrant, some scaleWarrant, some regimeWarrant⟩⟩

private def unresolvedSelection : Request :=
  ⟨candidate.measured, commonQuantity, anchorProfile, targetProfile, observed,
    ⟨selectEvidence anchorWarrant, some (selectEvidence locationWarrant), some (selectEvidence scaleWarrant), some (selectEvidence regimeWarrant)⟩,
    ⟨(1 / 5), (1 / 10), (3 / 10), (3 / 5)⟩, (11 / 10)⟩

private def unresolvedInput : Originals :=
  ⟨⟨raw (include_str "../../fixtures/discrepancy_transfer/unresolved/request.json"), ⟨"sha256:1113b2d14583f2c40228bebbdab8cb79bd9d16e2d9215f46cb16ce6b6389d785", 3271⟩⟩,
    ⟨raw (include_str "../../fixtures/discrepancy_transfer/unresolved/report.json"), ⟨"sha256:d005fcc08ff89c53f7ca8fb042961f3ba4ffbbd585427d08944adfefc9082243", 280⟩⟩,
    context true, [ordinaryObservation, rareObservation], ⟨anchorWarrant, some locationWarrant, some scaleWarrant, some regimeWarrant⟩⟩

private def unchangedSelection : Request :=
  ⟨candidate.measured, commonQuantity, anchorProfile, anchorProfile, observed,
    ⟨selectEvidence anchorWarrant, none, none, none⟩,
    ⟨(1 / 5), (0 / 1), (0 / 1), (0 / 1)⟩, (1 / 5)⟩

private def unchangedInput : Originals :=
  ⟨⟨raw (include_str "../../fixtures/discrepancy_transfer/unchanged/request.json"), ⟨"sha256:ea16f6ce51f5112d33d174a449455b7e25bc653859747a70d83d33c99565cedf", 2629⟩⟩,
    ⟨raw (include_str "../../fixtures/discrepancy_transfer/unchanged/report.json"), ⟨"sha256:bb1411c2a92c17d1c0bfe2c96af775d43b3378f461577c7b924f9135bfc3cfe4", 269⟩⟩,
    context false, [ordinaryObservation, rareObservation], ⟨anchorWarrant, none, none, none⟩⟩

private def interiorSelection : Request :=
  ⟨candidate.measured, commonQuantity, anchorProfile, ordinaryTargetProfile, observed,
    ⟨selectEvidence anchorWarrant, some (selectEvidence observedLocationWarrant), none, none⟩,
    ⟨(1 / 5), (1 / 10), (0 / 1), (0 / 1)⟩, (3 / 10)⟩

private def interiorInput : Originals :=
  ⟨⟨raw (include_str "../../fixtures/discrepancy_transfer/interior/request.json"), ⟨"sha256:4b349b9f7e4d5e9f4fa5e70f4c063cc099475297c5dcf43eabeb2d21ba77abb2", 2845⟩⟩,
    ⟨raw (include_str "../../fixtures/discrepancy_transfer/interior/report.json"), ⟨"sha256:60779a631109d35313a7d5a89d233d4f4a66ca6c10917292e7f7f18a026c693b", 274⟩⟩,
    context false, [ordinaryObservation, rareObservation], ⟨anchorWarrant, some observedLocationWarrant, none, none⟩⟩

private def pins (input : Originals) : Pins := ⟨input.request.measured, input.report.measured⟩

private def accepts (input : Originals) (approved : Request) (expected : DiscrepancyTransferRequest.Projection) : Bool :=
  match DiscrepancyTransferSource.replay input (pins input) approved limits 256 with
  | .error _ => false
  | .ok checked => decide (checked.report.val.result = expected)

#guard accepts transferInput transferSelection ⟨.extrapolated, true, .unobserved, 6/5, .withinLimit⟩
#guard accepts unresolvedInput unresolvedSelection ⟨.extrapolated, true, .unobserved, 6/5, .unresolved⟩
#guard accepts unchangedInput unchangedSelection ⟨.same, false, .same, 1/5, .withinLimit⟩
#guard accepts interiorInput interiorSelection ⟨.observed, false, .same, 3/10, .withinLimit⟩

open DiscrepancyTransfer (Stage Path Warranted)

private noncomputable def syntheticPath : Path :=
  ⟨fun stage => match stage with
    | .anchor => 1/5
    | .relocated => 3/10
    | .rescaled => 3/5
    | .target => 6/5,
    fun _ => 0⟩

theorem synthetic_path_attains_transferred_bound :
    Warranted syntheticPath ⟨1/5, 1/10, 3/10, 3/5⟩ ∧ |syntheticPath.discrepancy .target| = 6/5 := by
  constructor
  · constructor <;> norm_num [syntheticPath, Path.discrepancy, abs_of_nonneg]
  · norm_num [syntheticPath, Path.discrepancy, abs_of_nonneg]

#print axioms synthetic_path_attains_transferred_bound

private def refuses (input : Originals) (approved : Request) (expected : DiscrepancyTransferSource.Failure) : Bool :=
  match DiscrepancyTransferSource.replay input (pins input) approved limits 256 with
  | .ok _ => false
  | .error actual => decide (actual = expected)

-- unwarranted-observed-regime
#guard refuses
  { transferInput with report := ⟨raw (include_str "../../fixtures/discrepancy_transfer/controls/unwarranted-observed-regime/report.json"), ⟨"sha256:21ee8e3f5f74e9476104e34a19998d26e120c81c2af8a6c768976c60e3dea2c5", 280⟩⟩ }
  transferSelection
  .reportProjectionMismatch

-- dropped-scale-error
#guard refuses
  { transferInput with report := ⟨raw (include_str "../../fixtures/discrepancy_transfer/controls/dropped-scale-error/report.json"), ⟨"sha256:e365917884468f413cfed9b7ed9a8f662380b0a4e0b57ad92010be943f070882", 283⟩⟩ }
  transferSelection
  .reportProjectionMismatch

-- empirical-promotion
#guard refuses
  { transferInput with report := ⟨raw (include_str "../../fixtures/discrepancy_transfer/controls/empirical-promotion/report.json"), ⟨"sha256:b063675ec1f3cb275434d90013bfc3cc5e633757d33bb88f9a5d18ff793a906d", 306⟩⟩ }
  transferSelection
  .reportRejected

-- forged-tighter-pass
#guard refuses
  { unresolvedInput with report := ⟨raw (include_str "../../fixtures/discrepancy_transfer/controls/forged-tighter-pass/report.json"), ⟨"sha256:d588252a95ae2bf09ddf79905593c590c64b8c318bd0879b2669e8e4d7592af2", 282⟩⟩ }
  unresolvedSelection
  .reportProjectionMismatch

-- foreign-request-reference
#guard refuses
  { transferInput with report := ⟨raw (include_str "../../fixtures/discrepancy_transfer/controls/foreign-request-reference/report.json"), ⟨"sha256:f168d5da8099559480ba4cbd268071a60db2ea354525b671b0ae9f9909be7871", 282⟩⟩ }
  transferSelection
  .requestReferenceMismatch

-- missing-registered-location
#guard refuses
  { transferInput with
    request := ⟨raw (include_str "../../fixtures/discrepancy_transfer/controls/missing-registered-location/request.json"), ⟨"sha256:af8eca174b847dd658e84804e493e72c521bfa223881eafe0c413627756041b8", 3055⟩⟩,
    report := ⟨raw (include_str "../../fixtures/discrepancy_transfer/controls/missing-registered-location/report.json"), ⟨"sha256:f9092415fffbc72be361a01403ae01f0e2b0b75b0810f71699cc754752181a1f", 282⟩⟩ }
  { transferSelection with warrants := { transferSelection.warrants with location := none } }
  .warrantsSelectionMismatch

-- missing-registered-scale
#guard refuses
  { transferInput with
    request := ⟨raw (include_str "../../fixtures/discrepancy_transfer/controls/missing-registered-scale/request.json"), ⟨"sha256:24f320876bca9eb7af2f8b3865488d79db05c604c2f653f2bc8135c11d0b9fed", 3055⟩⟩,
    report := ⟨raw (include_str "../../fixtures/discrepancy_transfer/controls/missing-registered-scale/report.json"), ⟨"sha256:3722d8e551512d6cd60f84c1cede6dd590fa31030a9028d97b10daa04e6c360b", 282⟩⟩ }
  { transferSelection with warrants := { transferSelection.warrants with scale := none } }
  .warrantsSelectionMismatch

-- missing-registered-regime
#guard refuses
  { transferInput with
    request := ⟨raw (include_str "../../fixtures/discrepancy_transfer/controls/missing-registered-regime/request.json"), ⟨"sha256:2d54eae8848eb8a56f578cdc380652ef9ee9dcd05d1495cbdfd1dc3671f80e37", 3055⟩⟩,
    report := ⟨raw (include_str "../../fixtures/discrepancy_transfer/controls/missing-registered-regime/report.json"), ⟨"sha256:922d6104939a945b79cc1cd6a4309da559bcdb8abe19071b73bd8d8a37eb6ba1", 282⟩⟩ }
  { transferSelection with warrants := { transferSelection.warrants with regime := none } }
  .warrantsSelectionMismatch

-- invented-unchanged-error
#guard refuses
  { unchangedInput with
    request := ⟨raw (include_str "../../fixtures/discrepancy_transfer/controls/invented-unchanged-error/request.json"), ⟨"sha256:d9c6472140cc4ae150ea1908d3384ed8117a7b17139680fca3384319212ebe3d", 2630⟩⟩,
    report := ⟨raw (include_str "../../fixtures/discrepancy_transfer/controls/invented-unchanged-error/report.json"), ⟨"sha256:25756d56f8a29174ace56ac148be6718d96b3be2e5745278b6086e31f26bffe0", 269⟩⟩ }
  { unchangedSelection with budget := { unchangedSelection.budget with extrapolation := 1 / 10 } }
  (.scopeRejected .unmatchedWarrants)

-- unnecessary-unchanged-warrant
#guard refuses
  { unchangedInput with
    request := ⟨raw (include_str "../../fixtures/discrepancy_transfer/controls/unnecessary-unchanged-warrant/request.json"), ⟨"sha256:812173b3c5d8e555e9bcfad5bff8312cf7c535dbdddd9dc963e6280a7624eba7", 2843⟩⟩,
    report := ⟨raw (include_str "../../fixtures/discrepancy_transfer/controls/unnecessary-unchanged-warrant/report.json"), ⟨"sha256:556cba1cb82a25c3e69a6403843814740812a4bb341d78aee4037b3dbe198e9f", 269⟩⟩ }
  { unchangedSelection with warrants := { unchangedSelection.warrants with location := some (selectEvidence locationWarrant) } }
  .warrantsSelectionMismatch

-- shared-transition-warrant
#guard refuses
  { transferInput with
    request := ⟨raw (include_str "../../fixtures/discrepancy_transfer/controls/shared-transition-warrant/request.json"), ⟨"sha256:a369a1ee404e57e5bbad637e6492b55042936e42bcf3f34ee1b9611e70eb52c2", 3269⟩⟩,
    report := ⟨raw (include_str "../../fixtures/discrepancy_transfer/controls/shared-transition-warrant/report.json"), ⟨"sha256:56cb24b7ee7e0a9953af2d6e1c7d8fd1f5084b3343eb80a3843b071b21409246", 282⟩⟩ }
  { transferSelection with warrants := { transferSelection.warrants with scale := some ⟨locationWarrant.declaration.measured, scaleWarrant.evidence.measured⟩ } }
  (.scopeRejected .repeatedOriginal)

-- loosened-tolerance
#guard refuses
  { transferInput with
    request := ⟨raw (include_str "../../fixtures/discrepancy_transfer/controls/loosened-tolerance/request.json"), ⟨"sha256:f376a233e27ebb2a65470eb4b2fa8e1397d65d8ecfeb64a2d064024cdfdc32fe", 3269⟩⟩,
    report := ⟨raw (include_str "../../fixtures/discrepancy_transfer/controls/loosened-tolerance/report.json"), ⟨"sha256:45f9dbe81c6196a4336273bb77999e9bb37da35784f6e1385a21c956a584cae7", 282⟩⟩ }
  transferSelection
  .selectionMismatch

-- negative-tolerance
#guard refuses
  { transferInput with
    request := ⟨raw (include_str "../../fixtures/discrepancy_transfer/controls/negative-tolerance/request.json"), ⟨"sha256:5d90508c0f2f848c8fa82de011eea4a5e2957af8cb101d96f9161cb1bdf9217a", 3270⟩⟩,
    report := ⟨raw (include_str "../../fixtures/discrepancy_transfer/controls/negative-tolerance/report.json"), ⟨"sha256:d1b46f8f8c9d56f3f6795f6306bca1576fb9403ee6a97f0a6a8bfc2d0e834b07", 282⟩⟩ }
  { transferSelection with tolerance := -1 }
  .invalidTolerance

private def staleScale : EvidenceDocuments :=
  { scaleWarrant with declaration := ⟨raw (include_str "../../fixtures/discrepancy_transfer/controls/stale-scale-endpoint/warrant.json"), ⟨"sha256:746e8b402d9719f7047998800cfdc34f3636f7db3a6669414d10fe4779f6644a", 1344⟩⟩ }

-- stale-scale-endpoint
#guard refuses
  { transferInput with
    request := ⟨raw (include_str "../../fixtures/discrepancy_transfer/controls/stale-scale-endpoint/request.json"), ⟨"sha256:2a6922cb655f84da7f460379966d9546d2cfd6b313cf6b44d427b703bdf9f59c", 3269⟩⟩,
    report := ⟨raw (include_str "../../fixtures/discrepancy_transfer/controls/stale-scale-endpoint/report.json"), ⟨"sha256:1558c4a9c12873f17e08785e67e0309748510ba6145e5c5d7df331b72536efb9", 282⟩⟩,
    warrants := { transferInput.warrants with scale := some staleScale } }
  { transferSelection with warrants := { transferSelection.warrants with scale := some (selectEvidence staleScale) } }
  (.warrantRejected .scale .scopeMismatch)

-- substituted-regime-evidence
#guard refuses
  { transferInput with warrants := { transferInput.warrants with regime := some { regimeWarrant with evidence := ⟨raw (include_str "../../fixtures/discrepancy_transfer/controls/substituted-regime-evidence/evidence.json"), ⟨"sha256:f6542122085d76e99c74021ff00388e529f8a1ed8b3c4f5fb86e2a18691561ff", 704⟩⟩ } } }
  transferSelection
  (.warrantRejected .regime .originalMismatch)

private def foreignScope : EvidenceDocuments :=
  { rareObservation with declaration := ⟨raw (include_str "../../fixtures/discrepancy_transfer/controls/foreign-observed-scale/observation.json"), ⟨"sha256:a21a1727bffa4a7d9611b6591e98132ce9281331f3c3ca78a0b1a3a8b6f51d90", 900⟩⟩ }

private def changedObservationSelection : List SelectedObservation :=
  [⟨commonQuantity, ⟨observedAnchorProfile, ordinaryObservation.declaration.measured⟩, ordinaryObservation.evidence.measured⟩,
    ⟨commonQuantity, ⟨observedRareProfile, foreignScope.declaration.measured⟩, rareObservation.evidence.measured⟩]

-- foreign-observed-scale
#guard refuses
  { transferInput with
    request := ⟨raw (include_str "../../fixtures/discrepancy_transfer/controls/foreign-observed-scale/request.json"), ⟨"sha256:9fcf56b48880f1dbd3ff06b5d0553b9a8ea17ea5d6609c3f1b9645f552fcf19a", 3269⟩⟩,
    report := ⟨raw (include_str "../../fixtures/discrepancy_transfer/controls/foreign-observed-scale/report.json"), ⟨"sha256:27bff8810279604665e9711078fb3775187c699658f7533d82eaab67468db939", 282⟩⟩,
    observations := [ordinaryObservation, foreignScope] }
  { transferSelection with observations := changedObservationSelection }
  (.observationRejected .scopeMismatch)

-- omitted-operator
#guard refuses
  { transferInput with context := context false }
  transferSelection
  .contextMismatch

-- stale-coordinate-frame
#guard refuses
  { transferInput with context := { (context true) with spatialFrame := clock } }
  transferSelection
  .contextMismatch

-- missing-adopted-observation
#guard refuses
  { transferInput with observations := [ordinaryObservation] }
  transferSelection
  .observationCountMismatch

-- missing-scale-original
#guard refuses
  { transferInput with warrants := { transferInput.warrants with scale := none } }
  transferSelection
  (.warrantRosterMismatch .scale)

end GeoLean.DiscrepancyTransferFixture

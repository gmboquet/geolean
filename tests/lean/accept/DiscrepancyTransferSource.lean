import GeoLean.Validation.CalibrationPredictionSource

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

namespace Composition

open CalibrationPredictionOriginals (Study TrialOriginals)
open CalibrationPredictionPartition (Block Identity)

private def physicalInput : CalibrationPredictionPhysical.Inputs :=
  ⟨transferInput, pins transferInput, transferSelection, limits, 256⟩

private def protocol : Document :=
  ⟨raw (include_str "../../fixtures/calibration_prediction_composition/original/protocol.json"), ⟨"sha256:f1572aac61b4e59753eadcda26d06b4540d63706c79b8fcec2f1ecdac9f8491b", 84⟩⟩

private def selectionRule : Document :=
  ⟨raw (include_str "../../fixtures/calibration_prediction_composition/original/selection-rule.json"), ⟨"sha256:94f7ff023f550381bf5f23e2afca3118a3bdba837eee82a0257ab0256b8a214a", 96⟩⟩

private def jointLaw : Document :=
  ⟨raw (include_str "../../fixtures/calibration_prediction_composition/original/joint-law.json"), ⟨"sha256:4674c5d688ebf8c1275eb7eb6b84d3472d7f98f45925489c6cbe438f9e562d0f", 95⟩⟩

private def calibrationReading : Document :=
  ⟨raw (include_str "../../fixtures/calibration_prediction_composition/original/fit-measurement.json"), ⟨"sha256:979e43cb832862bdb1c1fc7f93a02773be11ac271046260363c331a1fe12a581", 93⟩⟩

private def sharedEvent : Document :=
  ⟨raw (include_str "../../fixtures/calibration_prediction_composition/original/shared-tail.json"), ⟨"sha256:a53fd75e518b6ca19e9721f23794f003d6018d034a787cf22e58aafe506db01b", 109⟩⟩

private def eligibleEvent : Document :=
  ⟨raw (include_str "../../fixtures/calibration_prediction_composition/original/eligibility-tail.json"), ⟨"sha256:c1469dec458be18e2365828f3ea6a3e7720e950b82b3581565721e3119db5bb8", 116⟩⟩

private def sharedWarrant : Document :=
  ⟨raw (include_str "../../fixtures/calibration_prediction_composition/original/shared-warrant.json"), ⟨"sha256:8906c4b25e2a738fb053b2c12b92b50af337c1d09fe5d2a856e9fbb6017cbe6c", 108⟩⟩

private def eligibleWarrant : Document :=
  ⟨raw (include_str "../../fixtures/calibration_prediction_composition/original/eligibility-warrant.json"), ⟨"sha256:3a98d2d65305833c5be354ce47c24a9029a2a533423767b211c8bfc59b996992", 115⟩⟩

private def studyIdentity : Identity :=
  ⟨candidate.measured, protocol.measured, selectionRule.measured, jointLaw.measured⟩

private def fitBlock : Block :=
  ⟨⟨"sha256:dcd0f3af161b52ef1a2552aa8c9e92dc8b7189b0c28a04d5aa5d3bba54da47d7", 88⟩, ⟨"sha256:ddbc0e163740fab7e604f6be20c31db9a461a2eb10ebb1bb6ee3838a64b1cce0", 95⟩, ⟨"sha256:60d78150ceffcddb839902dcc0e2eaa38122f697beebe807b13311ae8f8f0823", 86⟩, [⟨"sha256:01267d3c623c40d55dcf7bba825e905d59f990616fdb0d27e61243e208b672f2", 95⟩]⟩

private def firstBlock : Block :=
  ⟨⟨"sha256:2e5ddfab8be17e8049e375c9a38b65af3a92b5103f6834667a7e8989fffcdce0", 90⟩, ⟨"sha256:dbccd07d922e02851dc4ffdab6f5d144ffd3f83196dee31870dceffa278ef270", 97⟩, ⟨"sha256:b36dd5ac58bac1a1966a9b33cb2b5d98a983fef070580634dd5126a28ddc6c0d", 90⟩, [⟨"sha256:d92f092e16b1f757929a6f18c42840991d536818f2d11e5e0d7369fe99145829", 97⟩]⟩

private def secondBlock : Block :=
  ⟨⟨"sha256:8775a94d3854a7d843785ac001e17e333ad1b565ae8a723153d3b19ed8980965", 91⟩, ⟨"sha256:6f55f8383076cbd60637edc23345faa82d53e6bf744e2fd046b13866cfed7f18", 98⟩, ⟨"sha256:b36dd5ac58bac1a1966a9b33cb2b5d98a983fef070580634dd5126a28ddc6c0d", 90⟩, [⟨"sha256:634060bc9d5f764ec0630619e7f9d97d18c23313192ce492eab23d767bff08e5", 98⟩]⟩

private def firstTrial : TrialOriginals :=
  ⟨⟨raw (include_str "../../fixtures/calibration_prediction_composition/original/first-forecast.json"), ⟨"sha256:41d0c68ad3b0fd09ae878287ce4adc0c250460fc9f50d21556e78c935e790e5e", 1072⟩⟩,
    ⟨raw (include_str "../../fixtures/calibration_prediction_composition/original/first-forecast-payload.json"), ⟨"sha256:d2437c088ce91a77773b66f165d13578964c8498f52c42a8962492997fbeabe9", 69⟩⟩,
    ⟨raw (include_str "../../fixtures/calibration_prediction_composition/original/first-observation.json"), ⟨"sha256:de35c041658b3184b01b9f9506bc67438f9505fd436c789fe4c32b6259afea38", 1075⟩⟩,
    ⟨raw (include_str "../../fixtures/calibration_prediction_composition/original/first-observation-payload.json"), ⟨"sha256:905638becda198aa074b33721384ae6cfb60fac12186a2855436298f66ffdb56", 96⟩⟩⟩

private def secondTrial : TrialOriginals :=
  ⟨⟨raw (include_str "../../fixtures/calibration_prediction_composition/original/second-forecast.json"), ⟨"sha256:aa11e1dd1737129d98ebd371bea3579072769d61d3ba943339fd31eda195e7f1", 1072⟩⟩,
    ⟨raw (include_str "../../fixtures/calibration_prediction_composition/original/second-forecast-payload.json"), ⟨"sha256:e1bb486e4cc5bd2c9faa1e039de577af32d95054309ee26a92c6943ad26d57d2", 70⟩⟩,
    ⟨raw (include_str "../../fixtures/calibration_prediction_composition/original/second-observation.json"), ⟨"sha256:8c864731c758d671c5d260e5946dcf93c375a1e565a6e876fa6eb548bacef0ac", 1075⟩⟩,
    ⟨raw (include_str "../../fixtures/calibration_prediction_composition/original/second-observation-payload.json"), ⟨"sha256:3568331189426a1ab0d5384f83a54b90a93901a1183a6f0214b4ccf87e41c820", 96⟩⟩⟩

private def approvedStudy : Study :=
  ⟨⟨studyIdentity, [⟨fitBlock, calibrationReading.measured⟩],
    [⟨firstBlock, firstTrial.forecast.measured⟩, ⟨secondBlock, secondTrial.forecast.measured⟩]⟩, 40⟩

private def studyOriginals : CalibrationPredictionStudy.Originals :=
  ⟨⟨raw (include_str "../../fixtures/calibration_prediction_composition/study.json"), ⟨"sha256:d4c9cc4f9ab8c56facdfcba9f98b593f677d3a478839451a56f4e927f1db4a59", 2212⟩⟩,
    ⟨raw (include_str "../../fixtures/calibration_prediction_composition/release.json"), ⟨"sha256:ad37779916d5812d90d0a74cd9377007cfbcc9911cf8b1757c0a81a8159700c7", 1978⟩⟩,
    ⟨candidate, protocol, selectionRule, jointLaw⟩, [calibrationReading], [firstTrial, secondTrial]⟩

private def empiricalOriginals : CalibrationPredictionEmpirical.Originals :=
  ⟨⟨raw (include_str "../../fixtures/calibration_prediction_composition/empirical/request.json"), ⟨"sha256:44aef89226f52a968108065aee3660ab0e6424c18683eb06fd6e6451718d7ccb", 955⟩⟩,
    ⟨raw (include_str "../../fixtures/calibration_prediction_composition/empirical/report.json"), ⟨"sha256:1c56e2eb414c67e3911dae208d98f92eb261a6617bdb2d021a00186c487fac0a", 1011⟩⟩,
    [⟨sharedEvent, sharedWarrant⟩, ⟨eligibleEvent, eligibleWarrant⟩]⟩

private def covarianceOriginals : CalibrationPredictionMomentSource.Originals :=
  ⟨⟨raw (include_str "../../fixtures/calibration_prediction_composition/moments/basis.json"), ⟨"sha256:e752ffe56216dd64ebd3cdc388ca1beea947ca0bbbc353a408321b9047850e71", 645⟩⟩,
    ⟨raw (include_str "../../fixtures/calibration_prediction_composition/moments/report.json"), ⟨"sha256:0491a276ab28096e17d7f0046d027ca26ec9018e86d967b38ebbe559a1fce47e", 503⟩⟩⟩

private def approved : CalibrationPredictionRequest.Request :=
  ⟨⟨studyOriginals.study.measured, studyOriginals.release.measured⟩,
    ⟨empiricalOriginals.request.measured, empiricalOriginals.report.measured,
      ⟨sharedEvent.measured, sharedEvent.measured, eligibleEvent.measured⟩, 3/10⟩,
    ⟨physicalInput.pins.request, physicalInput.pins.report, commonQuantity, targetProfile⟩,
    ⟨covarianceOriginals.basis.measured, covarianceOriginals.report.measured⟩,
    ⟨1/5, 3/10, 6/5⟩, 17/10, 7/10⟩

private def composedInput : CalibrationPredictionSource.Originals :=
  ⟨⟨raw (include_str "../../fixtures/calibration_prediction_composition/composed/request.json"), ⟨"sha256:c4d4760411daf017c36b290064d874b416895c14c470008bceaab7f109868c78", 2178⟩⟩,
   ⟨raw (include_str "../../fixtures/calibration_prediction_composition/composed/report.json"), ⟨"sha256:0178cacaca2c5bed952aa2d3f6b3ed2c12473f1fc9068162d7513032c10d8b9d", 258⟩⟩,
   studyOriginals, empiricalOriginals, physicalInput, covarianceOriginals⟩

private def unresolvedComposition : CalibrationPredictionSource.Originals :=
  { composedInput with
    request := ⟨raw (include_str "../../fixtures/calibration_prediction_composition/unresolved/request.json"), ⟨"sha256:15087ed3c26d90af7a41a5463a9ca1e715bc99b564a7365e6f00470e6145039b", 2177⟩⟩
    report := ⟨raw (include_str "../../fixtures/calibration_prediction_composition/unresolved/report.json"), ⟨"sha256:75952728e39af8736f2def5c1b5743c69a6e961ad04fe53c0568f7412175d5e8", 249⟩⟩ }

private def compositionPins (input : CalibrationPredictionSource.Originals) : CalibrationPredictionSource.Pins := ⟨input.request.measured, input.report.measured⟩

private def accepts (input : CalibrationPredictionSource.Originals) (request : CalibrationPredictionRequest.Request) (expected : CalibrationPredictionRequest.Projection) : Bool :=
  match CalibrationPredictionSource.replay input (compositionPins input) request approvedStudy limits 256 with
  | .error _ => false
  | .ok checked =>
    decide (checked.report.val.result = expected ∧ checked.registered.trials.val.length = 2 ∧
      checked.empirical.risk.selected.uses.length = 3 ∧ checked.empirical.risk.selected.events.length = 2)

#guard accepts composedInput approved ⟨17/10, 7/10, 17, .withinRequirements⟩
#guard accepts unresolvedComposition { approved with minimumCoverage := 4/5 } ⟨17/10, 7/10, 17, .unresolved⟩

private def correlatedMoments : CalibrationPredictionMoments.Moments :=
  ⟨1, 2, ⟨2, 1, 10, 1, 2, -1⟩, [⟨1, 1, 1, -1⟩, ⟨1, 1, 0, 3⟩]⟩

theorem original_cross_terms_change_the_variance :
    correlatedMoments.Valid ∧ correlatedMoments.variance = 17 ∧
    correlatedMoments.variance ≠ correlatedMoments.covariance.biasVariance +
      correlatedMoments.covariance.calibrationVariance + correlatedMoments.covariance.predictionVariance := by
  decide +kernel

private def refuses (input : CalibrationPredictionSource.Originals) (request : CalibrationPredictionRequest.Request)
    (expected : CalibrationPredictionSource.Failure) : Bool :=
  match CalibrationPredictionSource.replay input (compositionPins input) request approvedStudy limits 256 with
  | .ok _ => false
  | .error actual => decide (actual = expected)

-- omitted-cross-covariance
#guard refuses
  { composedInput with report := ⟨raw (include_str "../../fixtures/calibration_prediction_composition/controls/omitted-cross-covariance/report.json"), ⟨"sha256:eaf40da8cc3d27855d96da0e1c12e814bb08613f8e0783cbb61ce60cd75639a0", 258⟩⟩ }
  approved
  .reportProjectionMismatch

-- fabricated-coverage
#guard refuses
  { composedInput with report := ⟨raw (include_str "../../fixtures/calibration_prediction_composition/controls/fabricated-coverage/report.json"), ⟨"sha256:aef454e8ecbb7301b0fbf3e09a9546705bc40faee5e85c9a4b5c10862b5f2e3f", 257⟩⟩ }
  approved
  .reportProjectionMismatch

-- empirical-promotion
#guard refuses
  { composedInput with report := ⟨raw (include_str "../../fixtures/calibration_prediction_composition/controls/empirical-promotion/report.json"), ⟨"sha256:616744121714ae3122ca8c022d2e88549117a2dd1ba9f6960d91f13d8491006c", 281⟩⟩ }
  approved
  .reportRejected

-- forged-unresolved-pass
#guard refuses
  { unresolvedComposition with report := ⟨raw (include_str "../../fixtures/calibration_prediction_composition/controls/forged-unresolved-pass/report.json"), ⟨"sha256:56bb35f43b0698cb0f6b922d250a3827e6cb008169a73bb48e3074b5c61e16a4", 258⟩⟩ }
  { approved with minimumCoverage := 4/5 }
  .reportProjectionMismatch

-- foreign-request
#guard refuses
  { composedInput with report := ⟨raw (include_str "../../fixtures/calibration_prediction_composition/controls/foreign-request/report.json"), ⟨"sha256:56bb35f43b0698cb0f6b922d250a3827e6cb008169a73bb48e3074b5c61e16a4", 258⟩⟩ }
  approved
  .reportReferenceMismatch

-- reduced-physical-radius
#guard refuses
  { composedInput with
    request := ⟨raw (include_str "../../fixtures/calibration_prediction_composition/controls/reduced-physical-radius/request.json"), ⟨"sha256:b4d9082cf52514cf1bd5b971f63b1e91fcad82d06b6b0f7282b5f325899e6a6a", 2178⟩⟩,
    report := ⟨raw (include_str "../../fixtures/calibration_prediction_composition/controls/reduced-physical-radius/report.json"), ⟨"sha256:76d8e322c35743723401745a164d435a52c2842504c587835337e33fec28a007", 258⟩⟩ }
  { approved with budget := { approved.budget with physical := 1/5 } }
  (.physicalRejected .radiusMismatch)

-- foreign-physical-report
#guard refuses
  { composedInput with physical := { physicalInput with
      pins := { physicalInput.pins with report := empiricalOriginals.report.measured } } }
  approved
  (.physicalRejected .selectionMismatch)

private def foreignLaw : CalibrationPredictionEmpirical.Originals :=
  { empiricalOriginals with
    request := ⟨raw (include_str "../../fixtures/calibration_prediction_composition/controls/foreign-empirical-law/risk-request.json"), ⟨"sha256:08f08ae3cb1fd861b989dcedb0803ad1d5abacac8d8d9190e56d7aab735818b9", 955⟩⟩
    report := ⟨raw (include_str "../../fixtures/calibration_prediction_composition/controls/foreign-empirical-law/risk-report.json"), ⟨"sha256:c76c79195b819ffccfe03af84c44355b38f09e9b820b3c034af5041f795874b2", 1011⟩⟩ }

-- foreign-empirical-law
#guard refuses
  { composedInput with
    request := ⟨raw (include_str "../../fixtures/calibration_prediction_composition/controls/foreign-empirical-law/request.json"), ⟨"sha256:67f94ae78e9079c5259a5653346192807d3c09b98d799db6cee93bc4d11779a3", 2178⟩⟩,
    report := ⟨raw (include_str "../../fixtures/calibration_prediction_composition/controls/foreign-empirical-law/report.json"), ⟨"sha256:16bf3d398b4dcbd6d4ca95fde6285bcc33d71dce3dc71b003e5946f3e23cc3c8", 258⟩⟩,
    empirical := foreignLaw }
  { approved with empirical := { approved.empirical with
      request := foreignLaw.request.measured
      report := foreignLaw.report.measured } }
  (.empiricalRejected .lawMismatch)

private def foreignEvents : CalibrationPredictionEmpirical.Originals :=
  { empiricalOriginals with
    request := ⟨raw (include_str "../../fixtures/calibration_prediction_composition/controls/foreign-failure-roster/risk-request.json"), ⟨"sha256:4ce3e65e4850b93e548604b1208036745ea19413629461ba7bf9705991d38300", 955⟩⟩
    report := ⟨raw (include_str "../../fixtures/calibration_prediction_composition/controls/foreign-failure-roster/risk-report.json"), ⟨"sha256:553e60786cfb9e40c9a85179e0c90ad544feff7f9d394d6dfff76c6e729280dc", 1011⟩⟩ }

-- foreign-failure-roster
#guard refuses
  { composedInput with
    request := ⟨raw (include_str "../../fixtures/calibration_prediction_composition/controls/foreign-failure-roster/request.json"), ⟨"sha256:252dd1edad69b080cb5d284521539c894ad5899ea41521a547bb4bacb36584d0", 2178⟩⟩,
    report := ⟨raw (include_str "../../fixtures/calibration_prediction_composition/controls/foreign-failure-roster/report.json"), ⟨"sha256:997d113b6cf9258aaf8dabdab610dc7fd1961d690f60ce0933757dee947164dd", 258⟩⟩,
    empirical := foreignEvents }
  { approved with empirical := { approved.empirical with
      request := foreignEvents.request.measured
      report := foreignEvents.report.measured } }
  (.empiricalRejected .eventRosterMismatch)

-- omitted-risk-warrant
#guard refuses
  { composedInput with empirical := { empiricalOriginals with marginals := [] } }
  approved
  (.empiricalRejected .marginalOriginalMismatch)

private def negativeGram : CalibrationPredictionMomentSource.Originals :=
  ⟨⟨raw (include_str "../../fixtures/calibration_prediction_composition/controls/negative-exact-gram-factor/basis.json"), ⟨"sha256:665c8cc8bb2ca16309af9b434dae4013472f063bf98e436dd448fb3f0b4893f1", 646⟩⟩,
    ⟨raw (include_str "../../fixtures/calibration_prediction_composition/controls/negative-exact-gram-factor/variance-report.json"), ⟨"sha256:24ff4a17c64fce1f8f2ff1de0083507b447ea4837ef8c75ad6419c312ceca779", 503⟩⟩⟩

-- negative-exact-gram-factor
#guard refuses
  { composedInput with
    request := ⟨raw (include_str "../../fixtures/calibration_prediction_composition/controls/negative-exact-gram-factor/request.json"), ⟨"sha256:9ebf2a78f9895de50b95707578e86fe20bca0ba6744d6dcfa5f40132221e2d2b", 2178⟩⟩,
    report := ⟨raw (include_str "../../fixtures/calibration_prediction_composition/controls/negative-exact-gram-factor/report.json"), ⟨"sha256:957abba1b2da33e12fed744e9d5cf8302e0667c1c5603046851a7a91bf2b8066", 258⟩⟩,
    covariance := negativeGram }
  { approved with covariance := ⟨negativeGram.basis.measured, negativeGram.report.measured⟩ }
  (.covarianceRejected .invalidCovariance)

private def lateBasis : CalibrationPredictionMomentSource.Originals :=
  ⟨⟨raw (include_str "../../fixtures/calibration_prediction_composition/controls/late-covariance-basis/basis.json"), ⟨"sha256:434fd80039615fba2f6324a114a08efecbab37f129d7f9e7b9f32c30d3e07943", 645⟩⟩,
    ⟨raw (include_str "../../fixtures/calibration_prediction_composition/controls/late-covariance-basis/variance-report.json"), ⟨"sha256:ce7d21b140d9c83cc90319ff881d9f01be87b414d9a8af09c257a3dea15f18ab", 503⟩⟩⟩

-- late-covariance-basis
#guard refuses
  { composedInput with
    request := ⟨raw (include_str "../../fixtures/calibration_prediction_composition/controls/late-covariance-basis/request.json"), ⟨"sha256:dbfa99a9f7555cae6492a9151e942a81ec3ca44690a38721caf71c5233bbcad2", 2178⟩⟩,
    report := ⟨raw (include_str "../../fixtures/calibration_prediction_composition/controls/late-covariance-basis/report.json"), ⟨"sha256:f9a61caeb9f03d1aa7b6253417e75dfda7b8a6b23b175fc262bacccf60075d1d", 258⟩⟩,
    covariance := lateBasis }
  { approved with covariance := ⟨lateBasis.basis.measured, lateBasis.report.measured⟩ }
  (.covarianceRejected .scopeMismatch)

-- held-out-basis-alias
#guard refuses
  { composedInput with
    request := ⟨raw (include_str "../../fixtures/calibration_prediction_composition/controls/held-out-basis-alias/request.json"), ⟨"sha256:408d64aa79a15def09703a69f9ae4dcb0155b698435461f86e83d16a90c89210", 2177⟩⟩,
    report := ⟨raw (include_str "../../fixtures/calibration_prediction_composition/controls/held-out-basis-alias/report.json"), ⟨"sha256:0560453e8d3452a7279eae463ebadcd6d0e14a1807eb5b0040de09be1dcea9f0", 258⟩⟩,
    covariance := { covarianceOriginals with basis := firstTrial.observationPayload } }
  { approved with covariance := { approved.covariance with basis := firstTrial.observationPayload.measured } }
  .heldOutLeakage

private def earlyObservation : CalibrationPredictionStudy.Originals :=
  { studyOriginals with
    release := ⟨raw (include_str "../../fixtures/calibration_prediction_composition/controls/not-prospective-observation/release.json"), ⟨"sha256:07abd80c1201b3f3168bb51469006b554395fb7de20f8a063056219024571bc8", 1978⟩⟩
    trials := [{ firstTrial with observation := ⟨raw (include_str "../../fixtures/calibration_prediction_composition/controls/not-prospective-observation/observation.json"), ⟨"sha256:710b817f2a20f69286450dfa0ce9ec6b824a91256fa43c6e8ee5601d8746edfa", 1075⟩⟩, observationPayload := firstTrial.observationPayload }, secondTrial] }

-- not-prospective-observation
#guard refuses
  { composedInput with
    request := ⟨raw (include_str "../../fixtures/calibration_prediction_composition/controls/not-prospective-observation/request.json"), ⟨"sha256:f5349aa852e0e71162744d8361c719f28807b3f950640890f4110985b92b8a02", 2178⟩⟩,
    report := ⟨raw (include_str "../../fixtures/calibration_prediction_composition/controls/not-prospective-observation/report.json"), ⟨"sha256:23fc1d387016bc9b9a957a88b328c16a4139fee905d92a4dfef3ed0469972b46", 258⟩⟩,
    study := earlyObservation }
  { approved with study := { approved.study with release := earlyObservation.release.measured } }
  (.studyRejected (.trialRejected .chronologyRejected))

private def fittedObservation : CalibrationPredictionStudy.Originals :=
  { studyOriginals with
    release := ⟨raw (include_str "../../fixtures/calibration_prediction_composition/controls/calibration-as-holdout-payload/release.json"), ⟨"sha256:1f87203c5e673d8640547e62c687517e9277a1ed593ac834544463350ef0ac3a", 1978⟩⟩
    trials := [{ firstTrial with observation := ⟨raw (include_str "../../fixtures/calibration_prediction_composition/controls/calibration-as-holdout-payload/observation.json"), ⟨"sha256:3e68f331264df5070f3d7734f4e14f7733bcc1cda4d6fda234a24373e50a801f", 1075⟩⟩, observationPayload := calibrationReading }, secondTrial] }

-- calibration-as-holdout-payload
#guard refuses
  { composedInput with
    request := ⟨raw (include_str "../../fixtures/calibration_prediction_composition/controls/calibration-as-holdout-payload/request.json"), ⟨"sha256:8bd3cfc35e51924dc742ac1f01e62142d19ce6063e20618da1fdc7df47ea3157", 2178⟩⟩,
    report := ⟨raw (include_str "../../fixtures/calibration_prediction_composition/controls/calibration-as-holdout-payload/report.json"), ⟨"sha256:55250454c30d609884b4105f739107459240e97df253c81eb7e61f1d2b39638e", 258⟩⟩,
    study := fittedObservation }
  { approved with study := { approved.study with release := fittedObservation.release.measured } }
  (.studyRejected .payloadLeakage)

-- omitted-held-out-trial
#guard refuses
  { composedInput with study := { studyOriginals with trials := [firstTrial] } }
  approved
  (.studyRejected .trialCountMismatch)

-- swapped-held-out-trials
#guard refuses
  { composedInput with study := { studyOriginals with trials := [secondTrial, firstTrial] } }
  approved
  (.studyRejected (.trialRejected .originalMismatch))

-- substituted-calibration-original
#guard refuses
  { composedInput with study := { studyOriginals with calibration := [protocol] } }
  approved
  (.studyRejected .calibrationMismatch)

end Composition

#print axioms Composition.original_cross_terms_change_the_variance

end GeoLean.DiscrepancyTransferFixture

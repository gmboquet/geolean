import GeoLean.Statistics.MeasuredGainSource
import GeoLean.Statistics.UniformUnit

namespace GeoLean.MeasuredGainFixture

open GeoLean.General (SourceIndex)
open GeoLean.RecordedRun
open GeoLean.Statistics
open MeasuredGain MeasuredGainSource
open GeoLean.Wire MeasureTheory Set
open scoped unitInterval MeasureTheory

set_option maxRecDepth 180000
set_option maxHeartbeats 45000000

private def raw (text : String) := text.toUTF8.data.toList
private def limits : Limits := {bytes := 65536}

deriving instance DecidableEq for FixedCampaign.Header, FixedCampaign.Sample, FixedCampaign.Run,
  FixedCampaign.Exposure, FixedCampaign.Outcome, FixedCampaign.Row, FixedCampaign.Campaign

private def originalPrimaryAxis : SourceIndex := ⟨"sha256:e18e5eec178c86d73ddb269ec50e018a3ab668953db18c2d5c9074f78cb37111", 130⟩
private def originalRegressionAxis : SourceIndex := ⟨"sha256:994660aa6ee6bb61e80d630ffaebc0cf88f6f1d6175c1c8e9860a3fe1cdcbecd", 130⟩
private def originalDiscoveryBlock : SourceIndex := ⟨"sha256:edcfedfed1ee366b524114c170e6589aa922d61d20a4bd71c0a8224007b6e067", 838⟩
private def originalDiscoveryDependence : SourceIndex := ⟨"sha256:0abf365057f0d9cb96209d107420decf8627e846ad4879fe5f327dfd4ce5a8c9", 99⟩
private def originalDiscoveryFootprint : SourceIndex := ⟨"sha256:da7c4fc581532a0f0a57edae5f58c749f8d73fd6c6ca4906c859b00ee61bddc5", 115⟩
private def originalDiscoveryWindow : SourceIndex := ⟨"sha256:192df7dd6b6524b342e222dcfc61658534d6d96a3cf556c6675a48cd465e6812", 86⟩
private def originalDiscoveryEvent : SourceIndex := ⟨"sha256:1ef3d7519883b56c965e687738aeaceb7e82c05730ef97085eb44440ecdcfb34", 107⟩
private def originalDiscoveryInstrument : SourceIndex := ⟨"sha256:3303ccc4dfc9f9c7a7bf9f190e3a938df8bdf204154aa11cb27f5a7ba1888b05", 108⟩
private def originalDiscoveryObservation1 : SourceIndex := ⟨"sha256:042794153549e04ab319a298e15d102733c72a33c95c11e25d4d5e86fdbe5eab", 110⟩
private def originalDiscoveryObservation2 : SourceIndex := ⟨"sha256:8e92a8213c102a55a74228e830cc1669e177f3f06e3b892495ee6bd696f98dd0", 110⟩
private def originalDiscoveryComparison : SourceIndex := ⟨"sha256:5ed648f8fa99ab4b557623d67bef24ff0b074352130944887cbf99172e429f10", 993⟩
private def originalPrompt : SourceIndex := ⟨"sha256:192b31536776abb06fcce1dc5f9aed2d189599a6149929e1377eb5487b36baf3", 138⟩
private def originalBaselineCheckpoint : SourceIndex := ⟨"sha256:0492a6ed84939f8abbe5a29cf290d828d40878caf89c8e0018fc8f1448b13afe", 106⟩
private def originalCandidateCheckpoint : SourceIndex := ⟨"sha256:99a5961f8e727591a95e1156c9c0b780cfb1b85c709ee5ad7c13c822c65accd4", 107⟩
private def originalTaskFamily : SourceIndex := ⟨"sha256:f56e663281104d608c9dd667b5eed3f08ddf23e1eb694beb670e45fa9a1aa44d", 129⟩
private def originalSourceFamily : SourceIndex := ⟨"sha256:b3a26c860a9ed5f465809981b180978a09d9d0b19379a2669b841d3a4fb5a493", 127⟩
private def originalGeneration : SourceIndex := ⟨"sha256:ca32f9f78992d113298dab5568a0563aa0eff4f860c377432128794423776cdf", 187⟩
private def originalMetric : SourceIndex := ⟨"sha256:432ecc0b1996973d7ec6b7607d5906c6ef11e93875378523cb18ff7c9191e6a4", 423⟩
private def originalPriorWarrant : SourceIndex := ⟨"sha256:0c96785d2499f82f01793b219595f6045fe5379447b4876d2887a1f80f17b772", 140⟩
private def originalDiscoveryReservation : SourceIndex := ⟨"sha256:d20ea4c531e56bbb74500f3f0900e90c2c58f2c6234d75bd458943e3d2c69fe4", 1335⟩
private def originalDiscoveryCampaign : SourceIndex := ⟨"sha256:4d47b9d56dd2745e7b61eb15d444bb4b7037146c809b02d123bab619582f7ab3", 1583⟩
private def originalProtocol : SourceIndex := ⟨"sha256:c549c0bcd3c8c8fdad297705b3934c1db3d6fe08198690c881ef5462c1002a8e", 141⟩
private def originalDiscoveryFamily : SourceIndex := ⟨"sha256:91c63f92c025c5c626039eba690e4fefcfdf4cc0d1dc9852ac7aa2cde1ca3a76", 114⟩
private def originalConfirmationLaw : SourceIndex := ⟨"sha256:ca6be84c75f4d92909e9819ebc199f83050d8eb7b40209e99d7fce53d3d20feb", 143⟩
private def originalFixedSelection : SourceIndex := ⟨"sha256:dc68cb7d789b6dc566606076d755288997c0d5d1e58375caf37aa6bac4c00abf", 134⟩
private def originalDiscoveryRoster : SourceIndex := ⟨"sha256:b00503ee903b506895620b6bd8ff6eeaaf7610c5f9b0e5d3791ae63665188e2f", 1083⟩
private def originalDevelopment : SourceIndex := ⟨"sha256:87a243ab58dc850f42a1c74783948d78fd43020b6c474021989e7f5412cec7a4", 100⟩
private def originalDiscoveryTrace : SourceIndex := ⟨"sha256:f68222147be2eba03400b0d645b4abc26fcc5d4eec694d3ee38f58189c72b18a", 183⟩
private def originalEvaluator : SourceIndex := ⟨"sha256:12b68a0f760e1cfec9ad2ed6fe1cd8ef335f556725ad2acaba65d3351778a3e2", 126⟩
private def originalDiscoveryAccessPolicy : SourceIndex := ⟨"sha256:24d22e01b8b60d5b9119b626993fd5714cb56edfdb8d0c83aeb5fec7bebe9b34", 286⟩
private def originalPlatform : SourceIndex := ⟨"sha256:b057d3b5c104e8a5700c6eb215d751e9fb3e6b26c746a6cb164a68895168f108", 137⟩
private def originalResourceMethod : SourceIndex := ⟨"sha256:2bb0d47eee9dc83040370193e5a7315435c81998d476742e6759e4209a202399", 189⟩
private def originalDiscoveryRegistration : SourceIndex := ⟨"sha256:2e8e02ee0a47554cd837b1834d5cb9cb5d3d440c0270d87f83df7155a68e5ef0", 1701⟩
private def originalDiscoveryBaselineObservation : SourceIndex := ⟨"sha256:d45f885be38cf7483690742d2c8e75fdb305bfb4ad528c7627a86f0ab5d93f71", 2170⟩
private def originalDiscoveryBaselineObserver : SourceIndex := ⟨"sha256:d7eac4fd137295d1eb72da093271cd5e77c95d00d14c6c5431becaea7d037342", 115⟩
private def originalDiscoveryBaselineResources : SourceIndex := ⟨"sha256:123216713df6a45df78dfb8c4f06e430f303ce230e2540d717734112d5553cb0", 138⟩
private def originalDiscoveryBaselineResult : SourceIndex := ⟨"sha256:8120749a3492d3ea373cf9877d68c8084270cb8d7cb276006b22990a14d3eaeb", 416⟩
private def originalDiscoveryCandidateObservation : SourceIndex := ⟨"sha256:fb6351e190eec534d85a41ffd78fb92b9fd62259d835245d27d99194c8d948e4", 2172⟩
private def originalDiscoveryCandidateObserver : SourceIndex := ⟨"sha256:ca143353c01d498f9101be3643dc721ae2199c26f9bf1a3a65b95cbe9aa987a3", 117⟩
private def originalDiscoveryCandidateResources : SourceIndex := ⟨"sha256:0ed9d15fcde3eecce73caead83a377fde388fea21e59b8df797456806af5ce9b", 139⟩
private def originalDiscoveryCandidateResult : SourceIndex := ⟨"sha256:f5c15faa368b834a09e878c2ccc3d00a9ca229af71162ae8c16587b394ac0801", 417⟩
private def originalDiscoveryAttempt : SourceIndex := ⟨"sha256:8e9bd9c7d9e7bd811ac4a0573dc5ad687093c33936ae4423771c03df2ecac6f6", 2183⟩
private def originalDiscoveryBaselineCapture : SourceIndex := ⟨"sha256:005d6a6d713a51dac24a2b859eb1050cafee6cc121658a83c82ca147ae77695b", 435⟩
private def originalDiscoveryCandidateCapture : SourceIndex := ⟨"sha256:479d04c3af9c0a54d9de32aef62cb3ce28dda61fc35743e8cd835436922a16b1", 436⟩
private def originalDiscoveryBaselineUtilityScore : SourceIndex := ⟨"sha256:457dac760be63590e3c64aca2ebbe6f87a1f4614736316c7d3b5a89fc8536bf8", 336⟩
private def originalDiscoveryCandidateUtilityScore : SourceIndex := ⟨"sha256:d1e52f6bc3614b6ae4e790196391892d3df017af223108080d993e16c0baa855", 337⟩
private def originalDiscoveryBaselineLossScore : SourceIndex := ⟨"sha256:8751a3a4b0c5c2176d565b088d7d7abe30429ea497c45274d35601952728d47d", 333⟩
private def originalDiscoveryCandidateLossScore : SourceIndex := ⟨"sha256:b36941231a1fc6451e428461186fb93803c13a3b6c06c48bf85cc503d6a85822", 334⟩
private def originalDiscoveryJournalRequest : SourceIndex := ⟨"sha256:bd58a64e40577a7290c0fffcd1abc89a3e5b5b4af3a83540cfe18ea457be9cb5", 3171⟩
private def originalDiscoveryJournalReport : SourceIndex := ⟨"sha256:00be4f54f5711ba619aa69638969c4f4c7d1e630aea95b093592a7311e06dd53", 3602⟩
private def originalConfirmationBlock : SourceIndex := ⟨"sha256:59d5aaef6a1c8a5f4687aece7284eb9fba47f2ecaf4090b2341fc8d4ac3a4c52", 842⟩
private def originalConfirmationDependence : SourceIndex := ⟨"sha256:0010abc851010e88c734bfa9022a3d5acc7ce0fba8c205e0cf516655a34d7b9a", 105⟩
private def originalConfirmationFootprint : SourceIndex := ⟨"sha256:bc76d7138dd642e88a0800ce2af011e2b3563ec5daf6e2fe7137f5d1b379b5a7", 121⟩
private def originalConfirmationWindow : SourceIndex := ⟨"sha256:2d4f7cb528523c4536c663e721cb08588c5bf2c2b2962f06eef9b1d8b3f3d38d", 90⟩
private def originalConfirmationEvent : SourceIndex := ⟨"sha256:ee29cf45300af32fa28809b6a8a1e5e516754067068dd8792abe34190f24a1d7", 113⟩
private def originalConfirmationInstrument : SourceIndex := ⟨"sha256:89800b100181f832b10f0698ad8df07fa396eaadfd41dc293883e74452fd8b58", 114⟩
private def originalConfirmationObservation1 : SourceIndex := ⟨"sha256:c1f55fbec7d2d7ed9ea64f4939c21b83c28dc2d66b1b96cf2ce0aac210240703", 116⟩
private def originalConfirmationObservation2 : SourceIndex := ⟨"sha256:a9b4935cc950e97014603b0754eb63902da0ad939820b44d0784f75cd7ea4054", 116⟩
private def originalConfirmationComparison : SourceIndex := ⟨"sha256:de61f49accca29d85b88a8e8c232e078cf7dc282e7e7e758f21a5fce79b42de1", 996⟩
private def originalConfirmationReservation : SourceIndex := ⟨"sha256:97665f03111235e0031aaba84d2187c9051300db712a81af50f58c22bf6e2d9c", 1340⟩
private def originalConfirmationCampaign : SourceIndex := ⟨"sha256:82e62470f20e568799cfb9731f9a9f2f30047f29770a0cb80614782c6302bfe8", 1588⟩
private def originalConfirmationFamily : SourceIndex := ⟨"sha256:110f16e2d830d6692a967be52663191c0be50303a721eae3b5266372e1052654", 120⟩
private def originalConfirmationRoster : SourceIndex := ⟨"sha256:600335444b8670d727caad385b00c727875e797b5926200bf7c45464f43a2bdf", 1087⟩
private def originalConfirmationTrace : SourceIndex := ⟨"sha256:345c30554e5b9715cc3c6686fbae98a6820e437406581367ab936708e19ca339", 186⟩
private def originalConfirmationAccessPolicy : SourceIndex := ⟨"sha256:7b11dd0d1d42822dfcd1123991569f228393c7efa2e7ccc47522d8788f490758", 289⟩
private def originalConfirmationRegistration : SourceIndex := ⟨"sha256:b4fa4fe66e34c761ab01e0411aadedecbab1aba8084a9a86b0883fbcc3226b6b", 1704⟩
private def originalConfirmationBaselineObservation : SourceIndex := ⟨"sha256:ce30c181e007aa3a53b90d2713886135b44063d368ce7d412d6538989cffb600", 2176⟩
private def originalConfirmationBaselineObserver : SourceIndex := ⟨"sha256:0ec2824de113d354288b71d40adb9308527ea9b6f93e40498a9154e782beb76a", 121⟩
private def originalConfirmationBaselineResources : SourceIndex := ⟨"sha256:540509bd5a22d4aa9557f6e09a28c3c122dfd5acb02c6e30c35d1ac06393eea4", 141⟩
private def originalConfirmationBaselineResult : SourceIndex := ⟨"sha256:5e2be4e08b36e977f82168a3c5a6a60228f6c31b064ac8374357af45b816eaa8", 419⟩
private def originalConfirmationCandidateObservation : SourceIndex := ⟨"sha256:2f4011b8dd0d0f33ff7ccd8d2662da12b94eca83d59f3bb912389d92b8f7f9dd", 2178⟩
private def originalConfirmationCandidateObserver : SourceIndex := ⟨"sha256:7b448287eea77bf6bfbbc56592db783bf73fe90aeaec25565d278746fcbcda45", 123⟩
private def originalConfirmationCandidateResources : SourceIndex := ⟨"sha256:103e0767ac738380b583c890f65fa86f476f6bb6b394a0652de968ac2131b187", 142⟩
private def originalConfirmationCandidateResult : SourceIndex := ⟨"sha256:d0a8048c81c1e6f66cf78370d8bb7587f5a35c688119d258bfc7a8b1181e97e6", 420⟩
private def originalConfirmationAttempt : SourceIndex := ⟨"sha256:5a128ce8648b32342981ebb44e4a3b432ffa793f7a326617aaaef815a355d69c", 2191⟩
private def originalConfirmationBaselineCapture : SourceIndex := ⟨"sha256:339ac743dc0a8deb7e909bff76d17f651aa414e94b15a66cd48b0b8ec12e3723", 440⟩
private def originalConfirmationCandidateCapture : SourceIndex := ⟨"sha256:a521d10fbce61d21716ca240039ca49753736fde2820ac389f63873bdb8b342d", 441⟩
private def originalConfirmationBaselineUtilityScore : SourceIndex := ⟨"sha256:0667b602eccc885f3f0bf6f2cb3e8d09d91db4fc3ed5cec769aa3b3d6e1881b5", 339⟩
private def originalConfirmationCandidateUtilityScore : SourceIndex := ⟨"sha256:a40aa010df6729ce4b0edf22e48479b683bd16850418199369e7549e1ba009ba", 340⟩
private def originalConfirmationBaselineLossScore : SourceIndex := ⟨"sha256:1e31d319018425b79dbc9515b896bed3a68d6f251728117437f0a3f5500bcaca", 336⟩
private def originalConfirmationCandidateLossScore : SourceIndex := ⟨"sha256:edf53f9bcfd82c3fbc98247c2b10a7a459cbf61e0add39f1426c15c5a29bd16b", 337⟩
private def originalConfirmationJournalRequest : SourceIndex := ⟨"sha256:02b6881f85355907ff47a53c0dc448b4da7ca4c057386bce6545b851e6f588d3", 3174⟩
private def originalConfirmationJournalReport : SourceIndex := ⟨"sha256:91d2aa4289e3134cc22d2b594ad91a8faa858a78a732f9dffa4e00fdfed8c4d7", 3605⟩
private def originalConfirmationApproval : SourceIndex := ⟨"sha256:dd08e4ebc34d76de29f455d9ffaaf78a34b71cfb386b7ccad66461952120f14a", 2438⟩
private def originalIndependentReviewer : SourceIndex := ⟨"sha256:ad5bde027de71c975f6de89f6a4102c643264a3ecbdd6606ecd34bd280c7c66f", 139⟩
private def originalFormalApproval : SourceIndex := ⟨"sha256:679b6f78689c7b68da59b3747d2ff506f39005edf47458012bcac52fc3e155b8", 411⟩
private def originalFormalChecker : SourceIndex := ⟨"sha256:8a0842b76cdfdb2067a80e83f5301aae991b556a929ce26669700700f029157e", 105⟩
private def originalFormalPolicy : SourceIndex := ⟨"sha256:12b1d9f99dbcd8aff6924dc196f5917dfc73384838a5b2a8c34eda671d9605f0", 140⟩
private def originalRewardFitObservation : SourceIndex := ⟨"sha256:3c44e8a4ae028bb8f6902cf0ba3a71604f5cc223b836b4512eefa3c3d0c74cb8", 112⟩
private def originalCreditApproval : SourceIndex := ⟨"sha256:1d923868ede8326e28fda699463f2a2f85ab79df0f713e6569b656ee781a1a44", 556⟩
private def originalRewardPolicy : SourceIndex := ⟨"sha256:defd0baf440acfa2ee14ede4991f12659abe924ca6be57a4501a12e7e7fd5243", 141⟩
private def originalFixedReward : SourceIndex := ⟨"sha256:70de3b1227fd05fd32bc2912f0e3b3fff637db0fd958699af35245cafa22c848", 1948⟩
private def originalCheckpointTransition : SourceIndex := ⟨"sha256:51694577afb46b92afd8e1d65bac3e712f542d9d7908d5d978137b8813a49fdf", 748⟩
private def originalTransitionPolicy : SourceIndex := ⟨"sha256:937858b9185cc7701134e08fe118f06f5b6060fe50601abe895b0374ecfc124e", 148⟩
private def originalTransitionApprover : SourceIndex := ⟨"sha256:bb1f49db4e4a6ca2202153fb0e4b10a350408cef34d1029918440b021c85eb36", 120⟩
private def originalActiveReceipt : SourceIndex := ⟨"sha256:92ddfa3a741e1620444bab7160b9b2aeea0d1b912d33724512b3d3a9140f5472", 177⟩
private def originalTransitionScope : SourceIndex := ⟨"sha256:8f883f36077c86b2ba16f966dcad19e0b42a605f3daaa4df35deb0b4202b4f86", 292⟩
private def originalTransitionApproval : SourceIndex := ⟨"sha256:034656d2d6a470aff03b82e1bf35e3e5e65685e1b19e0c9772179e9aff0f822e", 990⟩

private def utility : Axis :=
  ⟨originalPrimaryAxis, .maximize, (1 / 4)⟩

private def loss : Axis :=
  ⟨originalRegressionAxis, .minimize, 0⟩

private def earlyBlock : CheckpointCampaign.Block :=
  ⟨originalDiscoveryBlock, originalDiscoveryDependence, ⟨originalDiscoveryFootprint, originalDiscoveryWindow, originalDiscoveryEvent, originalDiscoveryInstrument⟩, [originalDiscoveryObservation1, originalDiscoveryObservation2]⟩

private def earlyComparison : CheckpointCampaign.Comparison :=
  ⟨originalDiscoveryComparison, originalPrompt, originalBaselineCheckpoint, originalCandidateCheckpoint, originalTaskFamily, originalSourceFamily, originalGeneration, originalMetric, originalPriorWarrant⟩

private def earlyReservation : CheckpointCampaign.Reservation :=
  ⟨originalDiscoveryReservation, earlyComparison, 0, [originalDiscoveryBlock], 1, 2, (some 4), .completed, (1 / 20)⟩

private def earlyCampaign : CheckpointCampaign.Campaign :=
  ⟨originalDiscoveryCampaign, originalProtocol, 1, [earlyReservation]⟩

private def earlyJournal : CheckpointCampaign.Declaration :=
  ⟨originalDiscoveryFamily, originalConfirmationLaw, originalFixedSelection, ⟨originalDiscoveryRoster, [originalDevelopment], [earlyBlock]⟩, (1 / 10), [earlyCampaign]⟩

private def earlyReceipt : CheckpointCampaignSource.Receipt :=
  ⟨originalDiscoveryReservation, .completed, originalDiscoveryTrace⟩

private def earlyJournalReport : CheckpointCampaignSource.Report :=
  ⟨earlyJournal, [earlyReceipt], (1 / 20), (1 / 10), (some originalDiscoveryReservation)⟩

private def earlyJournalRequestBytes : List UInt8 :=
  raw (include_str "../../fixtures/measured_gain/discovery-journal-request.json")

private def earlyJournalReportBytes : List UInt8 :=
  raw (include_str "../../fixtures/measured_gain/discovery-journal-report.json")

private class EarlyOpened : Prop where
  request : Fields.decodeBytes CheckpointCampaignSource.decodeRequest earlyJournalRequestBytes limits = some earlyJournal
  report : Fields.decodeBytes CheckpointCampaignSource.decodeReport earlyJournalReportBytes limits = some earlyJournalReport

section
variable [EarlyOpened]

private def earlyCertificate : CheckpointCampaignSource.OriginalCertificate earlyJournalRequestBytes earlyJournalReportBytes limits :=
  ⟨earlyJournal, earlyJournalReport, EarlyOpened.request, EarlyOpened.report, rfl, by decide +kernel, rfl, by decide +kernel, rfl, by decide +kernel⟩

private def earlyConditions : Conditions :=
  ⟨originalProtocol, originalEvaluator, originalMetric, originalTaskFamily, [originalDiscoveryBlock], originalDiscoveryAccessPolicy, [originalDiscoveryObservation1, originalDiscoveryObservation2], originalPlatform, originalResourceMethod, ⟨9, 7, 8192, 2048, 1⟩⟩

private def earlySelection : Registration :=
  ⟨originalDiscoveryRegistration, originalDiscoveryCampaign, originalDiscoveryComparison, originalBaselineCheckpoint, originalCandidateCheckpoint, earlyConditions, 1⟩

private def earlyLink : ReservationLink earlySelection where
  requestBytes := earlyJournalRequestBytes
  reportBytes := earlyJournalReportBytes
  limits := limits
  journal := earlyCertificate
  campaign := earlyCampaign
  reservation := earlyReservation
  terminal := earlyReceipt
  enrolled := List.mem_cons_self ..
  reserved := List.mem_cons_self ..
  terminal_recorded := List.mem_cons_self ..
  terminal_selected := rfl
  terminal_completed := rfl
  completed := rfl
  campaign_exact := rfl
  comparison_exact := rfl
  checkpoints_exact := ⟨rfl, rfl⟩
  protocol_exact := rfl
  task_exact := rfl
  metric_exact := rfl
  cases_exact := rfl
  frozen_exact := rfl
  exposure := 4
  exposure_exact := rfl

private def earlyPair : Pair :=
  ⟨⟨originalDiscoveryBaselineObservation, originalDiscoveryBaselineObserver, originalDiscoveryRegistration, .baseline, originalBaselineCheckpoint, earlyConditions, [originalDiscoveryObservation1, originalDiscoveryObservation2], 4, 6, 7, originalDiscoveryBaselineResources, ⟨5, 4, 2048, 512, 1⟩, (.completed originalDiscoveryBaselineResult)⟩, ⟨originalDiscoveryCandidateObservation, originalDiscoveryCandidateObserver, originalDiscoveryRegistration, .candidate, originalCandidateCheckpoint, earlyConditions, [originalDiscoveryObservation1, originalDiscoveryObservation2], 4, 6, 7, originalDiscoveryCandidateResources, ⟨7, 6, 4096, 768, 1⟩, (.completed originalDiscoveryCandidateResult)⟩⟩

private def earlyAttempt : BlockAttempt :=
  ⟨originalDiscoveryAttempt, earlyBlock, (.completed ⟨originalDiscoveryBaselineCapture, originalDiscoveryBaselineObservation, 4, 6, [originalDiscoveryObservation1, originalDiscoveryObservation2]⟩ originalDiscoveryBaselineResult), (.completed ⟨originalDiscoveryCandidateCapture, originalDiscoveryCandidateObservation, 4, 6, [originalDiscoveryObservation1, originalDiscoveryObservation2]⟩ originalDiscoveryCandidateResult)⟩

private def earlyTrace : CompleteTrace earlyPair earlyLink where
  original := originalDiscoveryTrace
  matches_terminal := rfl
  matched := by decide +kernel
  attempts := [earlyAttempt]
  exact_roster := rfl
  unique_attempts := by decide
  exact_blocks := by
    intro row present
    have exactRow : row = earlyAttempt := List.mem_singleton.mp present
    subst row
    exact List.mem_cons_self ..
  baseline_matched := by
    change ∀ row ∈ [earlyAttempt], row.baseline.Valid earlyPair.baseline row.block 4
    decide +kernel
  candidate_matched := by
    change ∀ row ∈ [earlyAttempt], row.candidate.Valid earlyPair.candidate row.block 4
    decide +kernel

private def earlyScorePlan : ScorePlan earlySelection where
  original := originalMetric
  matches_metric := rfl
  weights := [(originalDiscoveryBlock, 1)]
  exact_roster := rfl
  nonnegative := by decide
  normalized := by decide +kernel
  primary := utility
  positive_gain := by decide +kernel
  regressions := [loss]
  unique_axes := by decide

private def earlyUtilityRow : ScoreRow :=
  ⟨earlyAttempt, 1, (some ⟨originalDiscoveryBaselineUtilityScore, originalDiscoveryBaselineResult, originalPrimaryAxis, ⟨(1 / 4), (1 / 4)⟩⟩), (some ⟨originalDiscoveryCandidateUtilityScore, originalDiscoveryCandidateResult, originalPrimaryAxis, ⟨(3 / 4), (3 / 4)⟩⟩)⟩

private def earlyUtilityReport : AxisReport earlyScorePlan earlyTrace :=
  ⟨utility, [earlyUtilityRow], rfl, rfl, by decide +kernel⟩

private def earlyLossRow : ScoreRow :=
  ⟨earlyAttempt, 1, (some ⟨originalDiscoveryBaselineLossScore, originalDiscoveryBaselineResult, originalRegressionAxis, ⟨(1 / 2), (1 / 2)⟩⟩), (some ⟨originalDiscoveryCandidateLossScore, originalDiscoveryCandidateResult, originalRegressionAxis, ⟨(1 / 4), (1 / 4)⟩⟩)⟩

private def earlyLossReport : AxisReport earlyScorePlan earlyTrace :=
  ⟨loss, [earlyLossRow], rfl, rfl, by decide +kernel⟩

private def earlyResults : Results earlyScorePlan earlyTrace :=
  ⟨earlyUtilityReport, [earlyLossReport], rfl, rfl⟩

private def early : Trial :=
  ⟨earlySelection, earlyPair, earlyLink, earlyTrace, earlyScorePlan, earlyResults⟩

private def earlyPins : JournalPins early :=
  ⟨originalDiscoveryJournalRequest, originalDiscoveryJournalReport,
    show originalDiscoveryJournalRequest.bytes = earlyJournalRequestBytes.length from by decide +kernel,
    show originalDiscoveryJournalReport.bytes = earlyJournalReportBytes.length from by decide +kernel⟩

end

private def lateBlock : CheckpointCampaign.Block :=
  ⟨originalConfirmationBlock, originalConfirmationDependence, ⟨originalConfirmationFootprint, originalConfirmationWindow, originalConfirmationEvent, originalConfirmationInstrument⟩, [originalConfirmationObservation1, originalConfirmationObservation2]⟩

private def lateComparison : CheckpointCampaign.Comparison :=
  ⟨originalConfirmationComparison, originalPrompt, originalBaselineCheckpoint, originalCandidateCheckpoint, originalTaskFamily, originalSourceFamily, originalGeneration, originalMetric, originalPriorWarrant⟩

private def lateReservation : CheckpointCampaign.Reservation :=
  ⟨originalConfirmationReservation, lateComparison, 0, [originalConfirmationBlock], 9, 10, (some 12), .completed, (1 / 20)⟩

private def lateCampaign : CheckpointCampaign.Campaign :=
  ⟨originalConfirmationCampaign, originalProtocol, 1, [lateReservation]⟩

private def lateJournal : CheckpointCampaign.Declaration :=
  ⟨originalConfirmationFamily, originalConfirmationLaw, originalFixedSelection, ⟨originalConfirmationRoster, [originalDevelopment], [lateBlock]⟩, (1 / 10), [lateCampaign]⟩

private def lateReceipt : CheckpointCampaignSource.Receipt :=
  ⟨originalConfirmationReservation, .completed, originalConfirmationTrace⟩

private def lateJournalReport : CheckpointCampaignSource.Report :=
  ⟨lateJournal, [lateReceipt], (1 / 20), (1 / 10), (some originalConfirmationReservation)⟩

private def lateJournalRequestBytes : List UInt8 :=
  raw (include_str "../../fixtures/measured_gain/confirmation-journal-request.json")

private def lateJournalReportBytes : List UInt8 :=
  raw (include_str "../../fixtures/measured_gain/confirmation-journal-report.json")

private class LateOpened : Prop where
  request : Fields.decodeBytes CheckpointCampaignSource.decodeRequest lateJournalRequestBytes limits = some lateJournal
  report : Fields.decodeBytes CheckpointCampaignSource.decodeReport lateJournalReportBytes limits = some lateJournalReport

section
variable [LateOpened]

private def lateCertificate : CheckpointCampaignSource.OriginalCertificate lateJournalRequestBytes lateJournalReportBytes limits :=
  ⟨lateJournal, lateJournalReport, LateOpened.request, LateOpened.report, rfl, by decide +kernel, rfl, by decide +kernel, rfl, by decide +kernel⟩

private def lateConditions : Conditions :=
  ⟨originalProtocol, originalEvaluator, originalMetric, originalTaskFamily, [originalConfirmationBlock], originalConfirmationAccessPolicy, [originalConfirmationObservation1, originalConfirmationObservation2], originalPlatform, originalResourceMethod, ⟨9, 7, 8192, 2048, 1⟩⟩

private def lateSelection : Registration :=
  ⟨originalConfirmationRegistration, originalConfirmationCampaign, originalConfirmationComparison, originalBaselineCheckpoint, originalCandidateCheckpoint, lateConditions, 9⟩

private def lateLink : ReservationLink lateSelection where
  requestBytes := lateJournalRequestBytes
  reportBytes := lateJournalReportBytes
  limits := limits
  journal := lateCertificate
  campaign := lateCampaign
  reservation := lateReservation
  terminal := lateReceipt
  enrolled := List.mem_cons_self ..
  reserved := List.mem_cons_self ..
  terminal_recorded := List.mem_cons_self ..
  terminal_selected := rfl
  terminal_completed := rfl
  completed := rfl
  campaign_exact := rfl
  comparison_exact := rfl
  checkpoints_exact := ⟨rfl, rfl⟩
  protocol_exact := rfl
  task_exact := rfl
  metric_exact := rfl
  cases_exact := rfl
  frozen_exact := rfl
  exposure := 12
  exposure_exact := rfl

private def latePair : Pair :=
  ⟨⟨originalConfirmationBaselineObservation, originalConfirmationBaselineObserver, originalConfirmationRegistration, .baseline, originalBaselineCheckpoint, lateConditions, [originalConfirmationObservation1, originalConfirmationObservation2], 12, 14, 15, originalConfirmationBaselineResources, ⟨5, 4, 2048, 512, 1⟩, (.completed originalConfirmationBaselineResult)⟩, ⟨originalConfirmationCandidateObservation, originalConfirmationCandidateObserver, originalConfirmationRegistration, .candidate, originalCandidateCheckpoint, lateConditions, [originalConfirmationObservation1, originalConfirmationObservation2], 12, 14, 15, originalConfirmationCandidateResources, ⟨7, 6, 4096, 768, 1⟩, (.completed originalConfirmationCandidateResult)⟩⟩

private def lateAttempt : BlockAttempt :=
  ⟨originalConfirmationAttempt, lateBlock, (.completed ⟨originalConfirmationBaselineCapture, originalConfirmationBaselineObservation, 12, 14, [originalConfirmationObservation1, originalConfirmationObservation2]⟩ originalConfirmationBaselineResult), (.completed ⟨originalConfirmationCandidateCapture, originalConfirmationCandidateObservation, 12, 14, [originalConfirmationObservation1, originalConfirmationObservation2]⟩ originalConfirmationCandidateResult)⟩

private def lateTrace : CompleteTrace latePair lateLink where
  original := originalConfirmationTrace
  matches_terminal := rfl
  matched := by decide +kernel
  attempts := [lateAttempt]
  exact_roster := rfl
  unique_attempts := by decide
  exact_blocks := by
    intro row present
    have exactRow : row = lateAttempt := List.mem_singleton.mp present
    subst row
    exact List.mem_cons_self ..
  baseline_matched := by
    change ∀ row ∈ [lateAttempt], row.baseline.Valid latePair.baseline row.block 12
    decide +kernel
  candidate_matched := by
    change ∀ row ∈ [lateAttempt], row.candidate.Valid latePair.candidate row.block 12
    decide +kernel

private def lateScorePlan : ScorePlan lateSelection where
  original := originalMetric
  matches_metric := rfl
  weights := [(originalConfirmationBlock, 1)]
  exact_roster := rfl
  nonnegative := by decide
  normalized := by decide +kernel
  primary := utility
  positive_gain := by decide +kernel
  regressions := [loss]
  unique_axes := by decide

private def lateUtilityRow : ScoreRow :=
  ⟨lateAttempt, 1, (some ⟨originalConfirmationBaselineUtilityScore, originalConfirmationBaselineResult, originalPrimaryAxis, ⟨(1 / 4), (1 / 4)⟩⟩), (some ⟨originalConfirmationCandidateUtilityScore, originalConfirmationCandidateResult, originalPrimaryAxis, ⟨(3 / 4), (3 / 4)⟩⟩)⟩

private def lateUtilityReport : AxisReport lateScorePlan lateTrace :=
  ⟨utility, [lateUtilityRow], rfl, rfl, by decide +kernel⟩

private def lateLossRow : ScoreRow :=
  ⟨lateAttempt, 1, (some ⟨originalConfirmationBaselineLossScore, originalConfirmationBaselineResult, originalRegressionAxis, ⟨(1 / 2), (1 / 2)⟩⟩), (some ⟨originalConfirmationCandidateLossScore, originalConfirmationCandidateResult, originalRegressionAxis, ⟨(1 / 4), (1 / 4)⟩⟩)⟩

private def lateLossReport : AxisReport lateScorePlan lateTrace :=
  ⟨loss, [lateLossRow], rfl, rfl, by decide +kernel⟩

private def lateResults : Results lateScorePlan lateTrace :=
  ⟨lateUtilityReport, [lateLossReport], rfl, rfl⟩

private def late : Trial :=
  ⟨lateSelection, latePair, lateLink, lateTrace, lateScorePlan, lateResults⟩

private def latePins : JournalPins late :=
  ⟨originalConfirmationJournalRequest, originalConfirmationJournalReport,
    show originalConfirmationJournalRequest.bytes = lateJournalRequestBytes.length from by decide +kernel,
    show originalConfirmationJournalReport.bytes = lateJournalReportBytes.length from by decide +kernel⟩

end

section
variable [EarlyOpened] [LateOpened]

private def confirmationPolicy : SamplingPolicy :=
  (.fixed originalFixedSelection 1)

private def confirmationReceipt : Confirmation early late where
  approval := originalConfirmationApproval
  reviewer := originalIndependentReviewer
  reviewer_separate_baseline := by
    change originalIndependentReviewer ≠ originalDiscoveryBaselineObserver
    decide
  reviewer_separate_candidate := by
    change originalIndependentReviewer ≠ originalDiscoveryCandidateObserver
    decide
  discoveryReleasedAt := 8
  discovery_recorded := show (7 : ℕ) ≤ 8 ∧ (7 : ℕ) ≤ 8 from by decide
  release_before_confirmation := show (8 : ℕ) < 12 from by decide
  same_checkpoints := ⟨rfl, rfl⟩
  same_protocol := rfl
  same_evaluator := rfl
  same_metric := rfl
  same_task_family := rfl
  same_primary := rfl
  same_regressions := rfl
  same_platform := rfl
  same_resource_method := rfl
  same_budget := rfl
  independent_physical_roles := by
    change [originalDiscoveryDependence].Disjoint [originalConfirmationDependence]
    exact List.disjoint_of_nodup_append (by decide)
  distinct_physical_support := by
    change [earlyBlock.support].Disjoint [lateBlock.support]
    exact List.disjoint_of_nodup_append (by decide)
  held_out_again := by
    change earlyBlock.observations.Disjoint lateBlock.observations
    exact List.disjoint_of_nodup_append (by decide)
  earlier_reads_excluded := by
    change (earlyBlock.observations ++ earlyBlock.observations).Disjoint lateBlock.observations
    have independent : earlyBlock.observations.Disjoint lateBlock.observations :=
      List.disjoint_of_nodup_append (by decide)
    intro original earlyRead lateRead
    rcases List.mem_append.mp earlyRead with sameRead | sameRead <;> exact independent sameRead lateRead
  excluded_from_earlier_development := by
    change [originalDevelopment].Disjoint lateBlock.observations
    exact List.disjoint_of_nodup_append (by decide)
  policy := confirmationPolicy
  sampling_matches := by
    change originalFixedSelection = originalFixedSelection ∧ (0 : ℕ) < 1 ∧ (1 : ℕ) = 1
    decide
  issued_exact := rfl

private def rewardHeader : FixedCampaign.Header :=
  ⟨"sha256:c549c0bcd3c8c8fdad297705b3934c1db3d6fe08198690c881ef5462c1002a8e", "sha256:ca32f9f78992d113298dab5568a0563aa0eff4f860c377432128794423776cdf", "f", "c", "q", 3, 0, 1, 2, 12, 18⟩

private def rewardRow0 : FixedCampaign.Row :=
  ⟨⟨0, "spec0", "sha256:3c44e8a4ae028bb8f6902cf0ba3a71604f5cc223b836b4512eefa3c3d0c74cb8", .fit⟩, ⟨"run0", "event0", "sha256:c549c0bcd3c8c8fdad297705b3934c1db3d6fe08198690c881ef5462c1002a8e", "sha256:ca32f9f78992d113298dab5568a0563aa0eff4f860c377432128794423776cdf", 0, "spec0", 3, 10⟩, ⟨"exposure0", "run0", "event0", "sha256:ca32f9f78992d113298dab5568a0563aa0eff4f860c377432128794423776cdf", "sha256:3c44e8a4ae028bb8f6902cf0ba3a71604f5cc223b836b4512eefa3c3d0c74cb8", [], 6, 7, 20⟩, ⟨"feedback0", "run0", "exposure0", "reward0", .completed, 12, 13, 30⟩⟩

private def rewardRow1 : FixedCampaign.Row :=
  ⟨⟨1, "spec1", "sha256:0affec42ff28d95102246cd937acf6e8492f0d43148fadd1a96d6b54e77fe182", .calibration⟩, ⟨"run1", "event1", "sha256:c549c0bcd3c8c8fdad297705b3934c1db3d6fe08198690c881ef5462c1002a8e", "sha256:ca32f9f78992d113298dab5568a0563aa0eff4f860c377432128794423776cdf", 1, "spec1", 4, 10⟩, ⟨"exposure1", "run1", "event1", "sha256:ca32f9f78992d113298dab5568a0563aa0eff4f860c377432128794423776cdf", "sha256:0affec42ff28d95102246cd937acf6e8492f0d43148fadd1a96d6b54e77fe182", [], 8, 9, 20⟩, ⟨"feedback1", "run1", "exposure1", "reward1", .failed, 14, 15, 30⟩⟩

private def rewardRow2 : FixedCampaign.Row :=
  ⟨⟨2, "spec2", "sha256:254fa19d87c8769e579e84493b77ab7c949389c8a145ffae31a9244e8615f6e0", .confirmation⟩, ⟨"run2", "event2", "sha256:c549c0bcd3c8c8fdad297705b3934c1db3d6fe08198690c881ef5462c1002a8e", "sha256:ca32f9f78992d113298dab5568a0563aa0eff4f860c377432128794423776cdf", 2, "spec2", 5, 10⟩, ⟨"exposure2", "run2", "event2", "sha256:ca32f9f78992d113298dab5568a0563aa0eff4f860c377432128794423776cdf", "sha256:254fa19d87c8769e579e84493b77ab7c949389c8a145ffae31a9244e8615f6e0", [], 10, 11, 20⟩, ⟨"feedback2", "run2", "exposure2", "reward2", .aborted, 16, 17, 30⟩⟩

private def rewardCampaign : FixedCampaign.Campaign :=
  ⟨rewardHeader, [rewardRow0, rewardRow1, rewardRow2]⟩

private def rewardBytes : List UInt8 :=
  raw (include_str "../../fixtures/measured_gain/fixed-reward.json")

private def qualifies : Trial → Prop :=
  fun trial => trial = early

private def validityProof : FormalValidity early qualifies :=
  ⟨originalFormalApproval, originalFormalChecker, originalFormalPolicy, originalCandidateCheckpoint, rfl, rfl⟩

private def feedbackPolicy : Trial → SourceIndex → Prop :=
  fun trial feedback => trial = early ∧ feedback = originalRewardFitObservation

private class CreditOpened : Prop where
  ledger : FixedCampaign.replay rewardBytes limits = some rewardCampaign

variable [CreditOpened]

private def credit : RewardEligibility early qualifies feedbackPolicy validityProof where
  approval := originalCreditApproval
  policy := originalRewardPolicy
  validityOriginal := originalFormalApproval
  validity_exact := rfl
  original := originalFixedReward
  originalBytes := rewardBytes
  limits := limits
  campaign := rewardCampaign
  reopened := CreditOpened.ledger
  protocol_exact := rfl
  generation_exact := rfl
  row := rewardRow0
  retained := List.mem_cons_self ..
  feedback := originalRewardFitObservation
  feedback_exact := rfl
  allowed := ⟨rfl, rfl⟩
  withdrawn := []
  eligible := by decide +kernel
  decidedAt := 31
  after_row := by decide

private def transition : CheckpointUpdate :=
  ⟨originalCheckpointTransition, originalTransitionPolicy, originalTransitionApprover, originalActiveReceipt, originalBaselineCheckpoint, originalCandidateCheckpoint, originalBaselineCheckpoint, 32⟩

private def approved : CheckpointUpdate → Prop :=
  fun update => update = transition

private theorem early_verdict : early.results.verdict = .met := by
  change compareAxes [compareBand utility (weightedPairedBand utility [earlyUtilityRow]),
    compareBand loss (weightedPairedBand loss [earlyLossRow])] = .met
  decide +kernel

private theorem late_verdict : late.results.verdict = .met := by
  change compareAxes [compareBand utility (weightedPairedBand utility [lateUtilityRow]),
    compareBand loss (weightedPairedBand loss [lateLossRow])] = .met
  decide +kernel

private def promotion (meaning : ConditionalMeaning I confirmationReceipt) :
    Promotion credit (show QualifiedGain meaning from ⟨early_verdict, late_verdict⟩) approved where
  scope := originalTransitionScope
  approval := originalTransitionApproval
  update := transition
  authorized := rfl
  selectedActive := originalBaselineCheckpoint
  active_exact := rfl
  previous_exact := rfl
  successor_exact := rfl
  rollback_exact := rfl
  changed := by decide
  after_reward := show (31 : ℕ) ≤ 32 from by decide
  after_confirmation := show (15 : ℕ) ≤ 32 ∧ (15 : ℕ) ≤ 32 from by decide

private def selected : Selection :=
  ⟨TrialSelection.fromTrial early, (some (TrialSelection.fromTrial late)), originalFormalPolicy, originalRewardPolicy, originalTransitionPolicy⟩

private def history : Filtration ℕ (inferInstance : MeasurableSpace I) where
  seq := fun _ => ⊥
  mono' := by intro _ _ _; exact le_rfl
  le' := fun _ => bot_le

private noncomputable def confirmationLaw : CheckpointCampaign.Interpretation I late.link.journal.selected where
  originalLaw := originalConfirmationLaw
  exact_law := rfl
  law := ⟨UniformUnit.law, inferInstance⟩
  history := history
  attempt := fun campaign index =>
    let row := (late.link.journal.selected.campaignAt campaign).atOrdinal index
    { exactWarrant := row.comparison.priorHistoryValidity
      same_warrant := rfl
      prior := ⊥
      prior_le := bot_le
      falsePromotion := ∅
      measured := MeasurableSet.empty
      conditional := by
        rw [condExp_bot, integral_indicator_one MeasurableSet.empty, measureReal_empty]
        exact Filter.Eventually.of_forall fun _ => by
          change Fin 1 at campaign
          fin_cases campaign
          change Fin 1 at index
          fin_cases index
          change (0 : ℝ) ≤ ((1 / 20 : ℚ) : ℝ)
          norm_num }
  exact_prior := fun _ _ => rfl

private def chosen : CheckpointCampaign.IssuedComparison late.link.journal.selected :=
  ⟨⟨0, show (0 : ℕ) < 1 from by decide⟩, ⟨0, show (0 : ℕ) < 1 from by decide⟩⟩

private noncomputable def conditional : ConditionalMeaning I confirmationReceipt where
  journalLaw := confirmationLaw
  select := fun _ => some chosen
  rule := .fixed originalFixedSelection 1 chosen (fun _ => Or.inr rfl)
  world := 0
  chosen := chosen
  observed_selection := rfl
  selected_campaign := rfl
  selected_reservation := rfl
  favorable := fun _ => True
  exact_observed_verdict := ⟨fun _ => late_verdict, fun _ => trivial⟩
  trueGain := fun _ _ => 1
  honest_fallback := by
    intro _ _ falseFavorable
    obtain ⟨axis, retained, failure⟩ := falseFavorable
    change axis ∈ [lateUtilityReport, lateLossReport] at retained
    simp only [List.mem_cons, List.not_mem_nil, or_false] at retained
    rcases retained with rfl | rfl
    · change (1 : ℝ) < ((1 / 4 : ℚ) : ℝ) at failure
      norm_num at failure
    · change (1 : ℝ) < ((0 : ℚ) : ℝ) at failure
      norm_num at failure

private def positive : Packet where
  selected := selected
  discovery := TrialProjection.fromTrial early earlyPins
  followUp := some (ConfirmedProjection.fromReceipt confirmationReceipt latePins)
  validity := ValidityProjection.fromValidity validityProof
  reward := RewardProjection.fromReward credit
  gain := .met
  update := .authorized originalTransitionScope originalTransitionApproval transition

private def requestBytes : List UInt8 := raw (include_str "../../fixtures/measured_gain/authorized-request.json")
private def packetBytes : List UInt8 := raw (include_str "../../fixtures/measured_gain/authorized-result.json")

private abbrev Replayed := {certificate : Certificate requestBytes packetBytes limits //
  certificate.packet = positive}

theorem original_matched_gain (checked : Replayed) :
    checked.val.packet.discovery.axes.map AxisProjection.band = [⟨1 / 2, 1 / 2⟩, ⟨1 / 4, 1 / 4⟩] := by
  rw [checked.property]
  change [weightedPairedBand utility [earlyUtilityRow], weightedPairedBand loss [earlyLossRow]] =
    [⟨1 / 2, 1 / 2⟩, ⟨1 / 4, 1 / 4⟩]
  decide +kernel

theorem exact_confirmation_family_risk (checked : Replayed) :
    Risk.Bound confirmationLaw.law.measure conditional.falseFavorable (1 / 10 : ℝ) := by
  have followUp : checked.val.packet.followUp = some (ConfirmedProjection.fromReceipt confirmationReceipt latePins) :=
    congrArg Packet.followUp checked.property
  have result := (checked.val.conditional_confirmation conditional latePins followUp).1
  rw [checked.property] at result
  change Risk.Bound confirmationLaw.law.measure conditional.falseFavorable ((1 / 10 : ℚ) : ℝ) at result
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using result

theorem checkpoint_approval_is_exact (checked : Replayed) :
    (transition.previous = originalBaselineCheckpoint ∧ transition.successor = originalCandidateCheckpoint ∧
      transition.rollback = transition.previous) ∧ approved transition ∧
      (0 < early.results.primary.band.lower ∧ 0 < late.results.primary.band.lower) :=
  checked.val.exact_authorized_checkpoint (promotion conditional) earlyPins latePins
    (congrArg Packet.discovery checked.property) (congrArg Packet.followUp checked.property)
    (congrArg Packet.validity checked.property) (congrArg Packet.reward checked.property)
    (congrArg Packet.update checked.property) (congrArg Packet.update checked.property)

theorem reward_does_not_repeat_or_survive_withdrawal (checked : Replayed) :
    (∀ key ∈ credit.row.creditInputs credit.campaign.header, key ∉ credit.withdrawn) ∧
      FixedCampaign.completedRewards rewardCampaign.header (rewardCampaign.rows ++ rewardCampaign.rows) [] =
        FixedCampaign.completedRewards rewardCampaign.header rewardCampaign.rows [] :=
  (checked.val.exact_eligible_credit credit earlyPins (congrArg Packet.discovery checked.property)
    (congrArg Packet.validity checked.property) (congrArg Packet.reward checked.property)).2

end

private def acceptsNative : Bool :=
  if earlyRequest : Fields.decodeBytes CheckpointCampaignSource.decodeRequest earlyJournalRequestBytes limits =
      some earlyJournal then
    if earlyReport : Fields.decodeBytes CheckpointCampaignSource.decodeReport earlyJournalReportBytes limits =
        some earlyJournalReport then
      if lateRequest : Fields.decodeBytes CheckpointCampaignSource.decodeRequest lateJournalRequestBytes limits =
          some lateJournal then
        if lateReport : Fields.decodeBytes CheckpointCampaignSource.decodeReport lateJournalReportBytes limits =
            some lateJournalReport then
          if rewardLedger : FixedCampaign.replay rewardBytes limits = some rewardCampaign then
            letI : EarlyOpened := ⟨earlyRequest, earlyReport⟩
            letI : LateOpened := ⟨lateRequest, lateReport⟩
            letI : CreditOpened := ⟨rewardLedger⟩
            match replay requestBytes packetBytes limits with
            | .error _ => false
            | .ok certificate =>
              match certificate.bindNative positive with
              | .error _ => false
              | .ok _ => true
          else false
        else false
      else false
    else false
  else false

#guard acceptsNative

private def hasResult (request report : String) (gain : Verdict) (check : Packet → Bool) : Bool :=
  match replay (raw request) (raw report) limits with
  | .ok verified => decide (verified.packet.gain = gain) && check verified.packet
  | .error _ => false

#guard hasResult (include_str "../../fixtures/measured_gain/authorized-request.json")
  (include_str "../../fixtures/measured_gain/authorized-result.json") .met (fun packet =>
    match packet.update with
    | .authorized _ _ update => decide (update = transition)
    | _ => false)

#guard hasResult (include_str "../../fixtures/measured_gain/declined-request.json")
  (include_str "../../fixtures/measured_gain/declined-result.json") .met (fun packet =>
    match packet.update, packet.reward with
    | .declined _, .eligible .. => true
    | _, _ => false)

#guard hasResult (include_str "../../fixtures/measured_gain/adverse-request.json")
  (include_str "../../fixtures/measured_gain/adverse-result.json") .adverse (fun packet =>
    match packet.discovery.axes, packet.validity, packet.reward with
    | [utilityAxis, lossAxis], .verified .., .held _ =>
      decide (utilityAxis.band = ⟨1 / 2, 1 / 2⟩ ∧ lossAxis.band = ⟨-1 / 4, -1 / 4⟩)
    | _, _, _ => false)

#guard hasResult (include_str "../../fixtures/measured_gain/incomplete-request.json")
  (include_str "../../fixtures/measured_gain/incomplete-result.json") .unresolved (fun packet =>
    match packet.discovery.axes, packet.discovery.attempts, packet.followUp with
    | [utilityAxis, lossAxis], [attempt], none =>
      match attempt.candidate with
      | .failed capture _ =>
        decide (capture.observations.length = 1 ∧ utilityAxis.band = ⟨-1 / 4, 3 / 4⟩ ∧
          lossAxis.band = ⟨-1 / 2, 1 / 2⟩)
      | _ => false
    | _, _, _ => false)

#guard hasResult (include_str "../../fixtures/measured_gain/no-confirmation-request.json")
  (include_str "../../fixtures/measured_gain/no-confirmation-result.json") .unresolved (fun packet =>
    match packet.followUp, packet.validity, packet.reward, packet.update with
    | none, .verified .., .eligible .., .declined _ => true
    | _, _, _, _ => false)

#print axioms original_matched_gain
#print axioms exact_confirmation_family_risk
#print axioms checkpoint_approval_is_exact
#print axioms reward_does_not_repeat_or_survive_withdrawal

end GeoLean.MeasuredGainFixture

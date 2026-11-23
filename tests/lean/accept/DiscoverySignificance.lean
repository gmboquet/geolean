import GeoLean.Statistics.DiscoverySignificanceSource
import GeoLean.Statistics.UniformUnit

namespace GeoLean.DiscoverySignificanceFixture

open GeoLean.General (SourceIndex)
open GeoLean.Statistics
open GeoLean.Statistics.DiscoverySignificance
open GeoLean.Statistics.DiscoverySignificanceSource
open GeoLean.Statistics.JointProxyInference (Band)
open GeoLean.Wire
open MeasureTheory Set
open scoped unitInterval

set_option maxRecDepth 40000
set_option maxHeartbeats 24000000

private def limits : Limits := {bytes := 24576}
private def raw (text : String) := text.toUTF8.data.toList

private def checked (requestText packetText : String) (request : Declaration) (packet : Packet)
    (requestExact : Fields.decodeBytes decodeDeclaration (raw requestText) limits = some request)
    (packetExact : Fields.decodeBytes decodePacket (raw packetText) limits = some packet)
    (valid : request.Valid ∧ packet.run.Valid request ∧ packet.result.Valid request packet.run ∧ packet.ValidEntity request) :
    Certificate (raw requestText) (raw packetText) limits :=
  ⟨request, packet, requestExact, packetExact, valid.1, valid.2.1, valid.2.2.1, valid.2.2.2⟩
private def refAcquisition : SourceIndex :=
  ⟨"sha256:1acea38f7f7ac4d46393bf0395b3910fe7616e645efc657d95d44be685c8cc7f", 185⟩
private def refAlternative : SourceIndex :=
  ⟨"sha256:891a53e0347f8cfdc61d4a2e4c24b389689f2c50073bd7532586df82631923cd", 98⟩
private def refAlternativeLaw : SourceIndex :=
  ⟨"sha256:cf0ba729cfb5919883340baf4f1c06df545ba1996fed2abea6dcf50f06012b03", 362⟩
private def refCalibration : SourceIndex :=
  ⟨"sha256:52affa28bb3d65d6dc77e90daa75a72549bdf2d7ac93de939b6c3498e584b4c4", 439⟩
private def refCandidate : SourceIndex :=
  ⟨"sha256:5d69216073623d2d8af97ec917d68c8f57f3b602bb0d1361f09117d6289ac7fb", 73⟩
private def refCollector : SourceIndex :=
  ⟨"sha256:90f272be3e2472322c820cbdaf23b8055a1a7d7bc17d89be5709842410b078ab", 59⟩
private def refCustody : SourceIndex :=
  ⟨"sha256:5e2f492ff4725176b8290c9d21d6708cc7906ba7440e4e5578df2a954762fb3e", 354⟩
private def refDependence : SourceIndex :=
  ⟨"sha256:dbca8c20b0931b0dc8130aec84fc398c6348ebcc3838406be43f12813e1eccce", 297⟩
private def refDesign : SourceIndex :=
  ⟨"sha256:5af1117a65b295bbc4c0cf80076d80bee4fdb0c89dec1c2409007e5798460993", 277⟩
private def refEntityA : SourceIndex :=
  ⟨"sha256:d680afbe2ea9914f2a07b0058cd359d2e8b03c6398ad7e7f154397a049cf7be1", 44⟩
private def refEntityB : SourceIndex :=
  ⟨"sha256:29cb91df2dbf29c81500d8ebe32cfaaf1148314fe7602a54ed6a8f57c8009b7f", 44⟩
private def refExpectedGlobalCapture0 : SourceIndex :=
  ⟨"sha256:dbb2ff594156a7db2793814a61d88cf4e98001061fe60f3aad4d078edc47b485", 456⟩
private def refExpectedGlobalCapture1 : SourceIndex :=
  ⟨"sha256:445370688f7f502fdbb2c40e97b051df9bf7cb33ba13d9f274e74ae275fa5ec9", 456⟩
private def refExpectedGlobalComputation : SourceIndex :=
  ⟨"sha256:e221a2cea155c95ecef81e3e274b8f81cdf9fcf2d133f5b6be59ead33a3b38c0", 418⟩
private def refExpectedGlobalOutput0 : SourceIndex :=
  ⟨"sha256:cca379543d8d7789c0dfa41d04f1ba6d28946cb27a7ff28410ac37ced55c875d", 267⟩
private def refExpectedGlobalOutput1 : SourceIndex :=
  ⟨"sha256:6fdb9d3388cb7556cc1ee19a3726012c70341e8c699f60102eaf060a71b3b14d", 267⟩
private def refExpectedGlobalRun : SourceIndex :=
  ⟨"sha256:7ffcc426d55803a5e8078cf4f711d42168505a70f3072357137a39faf4f6c80c", 393⟩
private def refExperiment : SourceIndex :=
  ⟨"sha256:ff9df28311faee518e716e720d14574e5b8634d82ea2d4a5611fdfcfd327167b", 86⟩
private def refFailedMeasurement : SourceIndex :=
  ⟨"sha256:124c86e4aa5ba38b8ed9b2a31404fc4e5334c307fe05bcedcd1a308121303af6", 91⟩
private def refFirstCell : SourceIndex :=
  ⟨"sha256:65082c65e2db5f96d820a045d7fc49af1e74d6daa956c5527fc28e49af931652", 278⟩
private def refFirstEvent : SourceIndex :=
  ⟨"sha256:11c1a30ed588e67a09ab7a15be37a6780eb4aa91865f630a27bbc36ae41a90c0", 223⟩
private def refFirstTest : SourceIndex :=
  ⟨"sha256:282e1fafceaad7bae1c349ec81f0c90fbc21e4ac5658c0a5a3f9b24b5b62f9e5", 272⟩
private def refFirstWarrant : SourceIndex :=
  ⟨"sha256:f35f3d2644767981a013147b1d9c1057e47cfcdfeaf91bdfce62abca71221aec", 367⟩
private def refGlobalStrictAnalysis : SourceIndex :=
  ⟨"sha256:141dd9eccc817baf4595db8a1c91f7616ec28d565b661411bf36d8b19ced3648", 518⟩
private def refGlobalStrictCapture0 : SourceIndex :=
  ⟨"sha256:645e22d861648cd7007ef886da10fd607c4b6d441b5bc901887be8fa8859f9ce", 454⟩
private def refGlobalStrictCapture1 : SourceIndex :=
  ⟨"sha256:0b280f7e58a1e9cbdd57798c4b091551459242b8db446dd9bdb5c3304c8d7002", 454⟩
private def refGlobalStrictOutput0 : SourceIndex :=
  ⟨"sha256:28380c24a84ca2e9ca5da85ac817f766190029e144b0ef034ed0ed94d6f2024f", 264⟩
private def refGlobalStrictOutput1 : SourceIndex :=
  ⟨"sha256:c2f6e456a3e8d94540e7f760072fd103d235f6f8f33fab240f56baf7295aee3a", 264⟩
private def refGlobalStrictRun : SourceIndex :=
  ⟨"sha256:fbb4b35b96a3722643d02876648e03d57415de036fe5bb37b81cc5aaad5321e1", 391⟩
private def refGlobalStrictTail0 : SourceIndex :=
  ⟨"sha256:9a66661cc1433e0e4a523fdf3f0467953ae0f1f479afae4beaea53d3164cfb3e", 325⟩
private def refGlobalStrictTail1 : SourceIndex :=
  ⟨"sha256:084f8cc28cc49bd4f22f1284e65088fe0ba68dd2d12965d07c4cd776e84a9dee", 325⟩
private def refNuisanceClass : SourceIndex :=
  ⟨"sha256:03914b29560559219ab7ab042a7fac91b8c448f6be6e332bc2af12f6f2ee8a43", 110⟩
private def refNull : SourceIndex :=
  ⟨"sha256:799cf6fa322c6280df2361f132234ce9fb83b666ef21c44369477a3d4171fb51", 81⟩
private def refObservation : SourceIndex :=
  ⟨"sha256:9dc1e6cafbcffc812c98ed0f58349d7b6e268a3b43cd88037d2bb5aa35d7fb6d", 87⟩
private def refObservedGlobalAdequacy : SourceIndex :=
  ⟨"sha256:86bfd6ab154de0a71a9f235c64d4ebfc9de5a4086bc55e854f64f9f0e3ab2de0", 279⟩
private def refObservedGlobalAnalysis : SourceIndex :=
  ⟨"sha256:935daa5b93c107f7ddcea0bcfbb4c7ba6aab2c4b7f5cebba014bbe816cabf62e", 520⟩
private def refObservedGlobalCapture0 : SourceIndex :=
  ⟨"sha256:34958cb5986a914b665f3bedee94566ef9dfde128e75bbb49aa317eeee7b5310", 456⟩
private def refObservedGlobalCapture1 : SourceIndex :=
  ⟨"sha256:2db99a908ba219f5817446f4e4c8801c22d1edd8074abc7dfc3b044ca4e21abc", 456⟩
private def refObservedGlobalCompetingClass : SourceIndex :=
  ⟨"sha256:f2cfb3a2cb23821cb5a34d6d0aa8470ac7174cbbcbf180f897071335f8938eb4", 285⟩
private def refObservedGlobalEntitySelection : SourceIndex :=
  ⟨"sha256:c70e7c974322697d53b22410d609e889fe8df3516eac0ed54c82dcc4dff1df3d", 386⟩
private def refObservedGlobalOutput0 : SourceIndex :=
  ⟨"sha256:ad3132cdafd74fd3e841ca80e9666d8ea7b8f51b3b4f8248f080288230bc5659", 266⟩
private def refObservedGlobalOutput1 : SourceIndex :=
  ⟨"sha256:9eefcfb567d5b188940e2b645d7be7c4befb16ee680fc83333183832cf62e163", 266⟩
private def refObservedGlobalPredictionRule : SourceIndex :=
  ⟨"sha256:e188fae5c69eef20d9cfd07e3bc0b98c398de83675e3886951b3b2ecf387070e", 312⟩
private def refObservedGlobalRival : SourceIndex :=
  ⟨"sha256:2751f2b14f9e21625b11f6d3253bc226171a8e2048b50495e5e112e8f1aa68e2", 374⟩
private def refObservedGlobalRun : SourceIndex :=
  ⟨"sha256:33db17abb97ae202614e27c3b2f58fe4b87449560eea464a820c776011e6041d", 393⟩
private def refObservedGlobalTail0 : SourceIndex :=
  ⟨"sha256:72e57bbb9c4f1c0df66678d7f841c2eb6f3d7482a44829da78eee913959a54ce", 327⟩
private def refObservedGlobalTail1 : SourceIndex :=
  ⟨"sha256:59108002d97d8781e66d9c2358486cafa9fefa2497a04b14bca6e24bde75816b", 327⟩
private def refObservedLocalAnalysis : SourceIndex :=
  ⟨"sha256:1a8797c5feff53bd09bc6610aecb11c1cdbafb4cd80f1c6e8767e0a977780557", 525⟩
private def refObservedLocalCapture0 : SourceIndex :=
  ⟨"sha256:c02cb0eaf02858a50bdf3214c79b9284a850403207cfb1a22a1c79295d3531e9", 455⟩
private def refObservedLocalOutput0 : SourceIndex :=
  ⟨"sha256:80b41af48e312d4862eee04f82861efd1dc6aa06390ab9e413c5be88b3d2d871", 265⟩
private def refObservedLocalRun : SourceIndex :=
  ⟨"sha256:d3f0c5afaff232a35e9973fb07344dc1055011101cb3dde32f8140f548f40b93", 295⟩
private def refObservedLocalTail0 : SourceIndex :=
  ⟨"sha256:aeffdd338e3763fc3502a98a60b3623b1d22462fb7c9a3f64736200eb59db744", 326⟩
private def refObservedReviewedAdequacy : SourceIndex :=
  ⟨"sha256:01018553092b42f89db58a621914b679ad2beb89a8f92aaceaa522bcc0f872db", 281⟩
private def refObservedReviewedAnalysis : SourceIndex :=
  ⟨"sha256:77a4198bd2ea5a422f58e41b811933c155fc8af7e96bb4c85acdc1a9b5f8dcee", 1285⟩
private def refObservedReviewedCapture0 : SourceIndex :=
  ⟨"sha256:936d58758cb48c867ae11899793296376e013d0e3cd984fda47f9132d86e5665", 458⟩
private def refObservedReviewedCompetingClass : SourceIndex :=
  ⟨"sha256:2bb5fcbdad985472253a2ad614cc3eb4736faadcbea77e40cd1548892e086e80", 288⟩
private def refObservedReviewedDiscrimination : SourceIndex :=
  ⟨"sha256:97df2be153929c5f8da326555e1b5b6134bbaa202e2bf40825c55bcf65a600e4", 404⟩
private def refObservedReviewedEntitySelection : SourceIndex :=
  ⟨"sha256:4195b936fdcc139ea75afec098774a71e1c8b2f84ca4380fe856cadcad710e3c", 388⟩
private def refObservedReviewedOutput0 : SourceIndex :=
  ⟨"sha256:087e28344d99339c2c28d02e74fc4fbdb6fd1d8a0f06015670ec6eb4cce3024d", 268⟩
private def refObservedReviewedPredictionRule : SourceIndex :=
  ⟨"sha256:495277e5c2e3fec6f073a2cfc52d9d1b8b787bf733e0dfcfd915b55ad33d6728", 315⟩
private def refObservedReviewedRun : SourceIndex :=
  ⟨"sha256:d2ff976b4d639165e2986ed16852115f56579bf29e66ada2c89ffb67b93dd668", 298⟩
private def refObservedReviewedTail0 : SourceIndex :=
  ⟨"sha256:f542715d94e9c213d99c731d3ab18e5965558c60a1f5c6e220a5c9286c3517b2", 329⟩
private def refOperator : SourceIndex :=
  ⟨"sha256:c23662cc2e5afa6b9ebab610ef4211d88b09a506ecb7b57d78c8d1fa8e3e932f", 68⟩
private def refPublicModelArchive : SourceIndex :=
  ⟨"sha256:7959f7428ec5277fc039285e7e9da3ecdaec4218175f60685dcf69ae5e69b56b", 205⟩
private def refRelease : SourceIndex :=
  ⟨"sha256:e58620c330ee61260a02128cfc85355ef6fd0511c864792ad136765c3fea29a1", 263⟩
private def refReview : SourceIndex :=
  ⟨"sha256:be420cabade81addb081b444854a03c861174e1620d154985fff8c5b1de01f64", 347⟩
private def refReviewer : SourceIndex :=
  ⟨"sha256:d79abbcb05a476646df5126a8b7c650273e54d41799c713fb369839f0b3c1ecd", 69⟩
private def refRoster : SourceIndex :=
  ⟨"sha256:3c170512b25779ab45b838cc2b270860f30324756d1704b150c5e72703b9691b", 453⟩
private def refSecondCell : SourceIndex :=
  ⟨"sha256:fa80cb776094d241d01d085371f05c68434b1d9a0e4dcce2ceb3a1776729baa3", 279⟩
private def refSecondEvent : SourceIndex :=
  ⟨"sha256:e294fe22c2bd98a3d9a1d292ddb7b3799f7870babc7f2de7f430a57f42e90020", 224⟩
private def refSecondTest : SourceIndex :=
  ⟨"sha256:aefd507abb168da95acc4869855046b77ce45354ccb3f16e4f299b8b980afbf5", 273⟩
private def refSecondWarrant : SourceIndex :=
  ⟨"sha256:ad25bda856792d54be3f6c0b72bfb224ca68a4b932a39f7539e7f958da498f2a", 368⟩
private def refSimulator : SourceIndex :=
  ⟨"sha256:87c193cc03d2861a47909293aefe85bca4a2dbda1129f1fee86b1f6042febd54", 194⟩
private def refStatistic : SourceIndex :=
  ⟨"sha256:eca12a050269efe4f929c884c5d4a145ad27c47b6f5bb74feb5e894bc8171916", 93⟩
private def refUnresolvedGlobalCapture0 : SourceIndex :=
  ⟨"sha256:c5a1ecc6847bf4c2586cec00660a9434543adb46d779a411674e4e6ed204f881", 458⟩
private def refUnresolvedGlobalCapture1 : SourceIndex :=
  ⟨"sha256:3aae06077ead75a704d55800a62566a2f2f29f5952286899bf06c4ec0b8186f2", 442⟩
private def refUnresolvedGlobalOutput0 : SourceIndex :=
  ⟨"sha256:042f40c03c4e0331f05cb18dfbcffb0bd459c83b8fc95b0ec25615f4f36f5aed", 268⟩
private def refUnresolvedGlobalRun : SourceIndex :=
  ⟨"sha256:385b8dd62d990eecca89b016a9eda5af287153897b940d9694a1d4e7fcf5cc85", 395⟩

private def originals : Originals :=
  ⟨refExperiment, refCandidate, refNull, refAlternative,
    refStatistic, refNuisanceClass, refDependence, refCalibration⟩

private def cellFirst : Cell := ⟨refFirstCell, refFirstEvent, refFirstTest, .upper, (1)⟩
private def cellSecond : Cell := ⟨refSecondCell, refSecondEvent, refSecondTest, .upper, (1)⟩
private def observedMode : Mode := .observed refObservation refAcquisition refRelease 3
private def expectedMode : Mode := .expected refDesign refSimulator refAlternativeLaw
private def ticketLeft : DependentRiskSource.Marginal := ⟨refFirstEvent, refFirstWarrant, (1 / 10)⟩
private def ticketRight : DependentRiskSource.Marginal := ⟨refSecondEvent, refSecondWarrant, (1 / 10)⟩
private def singleRisk : DependentRiskSource.Declaration :=
  ⟨refDependence, [refFirstEvent], [ticketLeft], 1 / 10⟩
private def allRisk : DependentRiskSource.Declaration :=
  ⟨refDependence, [refFirstEvent, refSecondEvent], [ticketLeft, ticketRight], 1 / 5⟩

private def requestTextObservedLocal := include_str "../../fixtures/discovery_significance/observed-local-request.json"
private def packetTextObservedLocal := include_str "../../fixtures/discovery_significance/observed-local-result.json"
private def requestObservedLocal : Declaration :=
  ⟨originals, refRoster, [cellFirst, cellSecond], (.local refFirstCell), observedMode, 1, (1 / 10)⟩
private def rowObservedLocalFirst : Row :=
  ⟨cellFirst, refObservedLocalCapture0, 5, 6, .computed refObservedLocalOutput0 (1)⟩
private def runObservedLocal : Run :=
  ⟨requestObservedLocal, refObservedLocalRun, observedMode, 4, 10, [rowObservedLocalFirst]⟩
private def estimateObservedLocalFirst : TailEstimate :=
  ⟨rowObservedLocalFirst, refObservedLocalTail0, (9 / 100), (1 / 100)⟩
private def resultObservedLocal : ObservedProjection :=
  ⟨refObservedLocalAnalysis, .archive refPublicModelArchive,
    [estimateObservedLocalFirst], singleRisk, (1 / 10), true⟩
private def packetObservedLocal : Packet :=
  ⟨runObservedLocal, .observed resultObservedLocal, none⟩
private def certObservedLocal := checked requestTextObservedLocal packetTextObservedLocal requestObservedLocal packetObservedLocal
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def requestTextObservedGlobal := include_str "../../fixtures/discovery_significance/observed-global-request.json"
private def packetTextObservedGlobal := include_str "../../fixtures/discovery_significance/observed-global-result.json"
private def requestObservedGlobal : Declaration :=
  ⟨originals, refRoster, [cellFirst, cellSecond], .global, observedMode, 1, (1 / 5)⟩
private def rowObservedGlobalFirst : Row :=
  ⟨cellFirst, refObservedGlobalCapture0, 5, 6, .computed refObservedGlobalOutput0 (1)⟩
private def rowObservedGlobalSecond : Row :=
  ⟨cellSecond, refObservedGlobalCapture1, 6, 7, .computed refObservedGlobalOutput1 (0)⟩
private def runObservedGlobal : Run :=
  ⟨requestObservedGlobal, refObservedGlobalRun, observedMode, 4, 10, [rowObservedGlobalFirst, rowObservedGlobalSecond]⟩
private def estimateObservedGlobalFirst : TailEstimate :=
  ⟨rowObservedGlobalFirst, refObservedGlobalTail0, (9 / 100), (1 / 100)⟩
private def estimateObservedGlobalSecond : TailEstimate :=
  ⟨rowObservedGlobalSecond, refObservedGlobalTail1, (9 / 100), (1 / 100)⟩
private def resultObservedGlobal : ObservedProjection :=
  ⟨refObservedGlobalAnalysis, .archive refPublicModelArchive,
    [estimateObservedGlobalFirst, estimateObservedGlobalSecond], allRisk, (1 / 5), true⟩
private def packetObservedGlobal : Packet :=
  ⟨runObservedGlobal, .observed resultObservedGlobal, some (.ambiguous ⟨refObservedGlobalEntitySelection, refObservedGlobalCompetingClass, refObservedGlobalAdequacy, refObservation, refObservedGlobalPredictionRule⟩ refEntityA refEntityB refObservedGlobalRival)⟩
private def certObservedGlobal := checked requestTextObservedGlobal packetTextObservedGlobal requestObservedGlobal packetObservedGlobal
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def requestTextGlobalStrict := include_str "../../fixtures/discovery_significance/global-strict-request.json"
private def packetTextGlobalStrict := include_str "../../fixtures/discovery_significance/global-strict-result.json"
private def requestGlobalStrict : Declaration :=
  ⟨originals, refRoster, [cellFirst, cellSecond], .global, observedMode, 1, (3 / 20)⟩
private def rowGlobalStrictFirst : Row :=
  ⟨cellFirst, refGlobalStrictCapture0, 5, 6, .computed refGlobalStrictOutput0 (1)⟩
private def rowGlobalStrictSecond : Row :=
  ⟨cellSecond, refGlobalStrictCapture1, 6, 7, .computed refGlobalStrictOutput1 (0)⟩
private def runGlobalStrict : Run :=
  ⟨requestGlobalStrict, refGlobalStrictRun, observedMode, 4, 10, [rowGlobalStrictFirst, rowGlobalStrictSecond]⟩
private def estimateGlobalStrictFirst : TailEstimate :=
  ⟨rowGlobalStrictFirst, refGlobalStrictTail0, (9 / 100), (1 / 100)⟩
private def estimateGlobalStrictSecond : TailEstimate :=
  ⟨rowGlobalStrictSecond, refGlobalStrictTail1, (9 / 100), (1 / 100)⟩
private def resultGlobalStrict : ObservedProjection :=
  ⟨refGlobalStrictAnalysis, .archive refPublicModelArchive,
    [estimateGlobalStrictFirst, estimateGlobalStrictSecond], allRisk, (1 / 5), false⟩
private def packetGlobalStrict : Packet :=
  ⟨runGlobalStrict, .observed resultGlobalStrict, none⟩
private def certGlobalStrict := checked requestTextGlobalStrict packetTextGlobalStrict requestGlobalStrict packetGlobalStrict
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def requestTextObservedReviewed := include_str "../../fixtures/discovery_significance/observed-reviewed-request.json"
private def packetTextObservedReviewed := include_str "../../fixtures/discovery_significance/observed-reviewed-result.json"
private def requestObservedReviewed : Declaration :=
  ⟨originals, refRoster, [cellFirst, cellSecond], (.local refFirstCell), observedMode, 1, (1 / 10)⟩
private def rowObservedReviewedFirst : Row :=
  ⟨cellFirst, refObservedReviewedCapture0, 5, 6, .computed refObservedReviewedOutput0 (1)⟩
private def runObservedReviewed : Run :=
  ⟨requestObservedReviewed, refObservedReviewedRun, observedMode, 4, 10, [rowObservedReviewedFirst]⟩
private def estimateObservedReviewedFirst : TailEstimate :=
  ⟨rowObservedReviewedFirst, refObservedReviewedTail0, (9 / 100), (1 / 100)⟩
private def resultObservedReviewed : ObservedProjection :=
  ⟨refObservedReviewedAnalysis, .acquired refCollector refOperator refReviewer refCustody refReview refObservation refAcquisition refRelease,
    [estimateObservedReviewedFirst], singleRisk, (1 / 10), true⟩
private def packetObservedReviewed : Packet :=
  ⟨runObservedReviewed, .observed resultObservedReviewed, some (.identified ⟨refObservedReviewedEntitySelection, refObservedReviewedCompetingClass, refObservedReviewedAdequacy, refObservation, refObservedReviewedPredictionRule⟩ refEntityA refObservedReviewedDiscrimination)⟩
private def certObservedReviewed := checked requestTextObservedReviewed packetTextObservedReviewed requestObservedReviewed packetObservedReviewed
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def requestTextExpectedGlobal := include_str "../../fixtures/discovery_significance/expected-global-request.json"
private def packetTextExpectedGlobal := include_str "../../fixtures/discovery_significance/expected-global-result.json"
private def requestExpectedGlobal : Declaration :=
  ⟨originals, refRoster, [cellFirst, cellSecond], .global, expectedMode, 1, (1 / 5)⟩
private def rowExpectedGlobalFirst : Row :=
  ⟨cellFirst, refExpectedGlobalCapture0, 5, 6, .computed refExpectedGlobalOutput0 (1)⟩
private def rowExpectedGlobalSecond : Row :=
  ⟨cellSecond, refExpectedGlobalCapture1, 6, 7, .computed refExpectedGlobalOutput1 (0)⟩
private def runExpectedGlobal : Run :=
  ⟨requestExpectedGlobal, refExpectedGlobalRun, expectedMode, 4, 10, [rowExpectedGlobalFirst, rowExpectedGlobalSecond]⟩
private def resultExpectedGlobal : ExpectedProjection :=
  ⟨refExpectedGlobalComputation, (3 / 4), (0), ⟨(3 / 4), (3 / 4)⟩⟩
private def packetExpectedGlobal : Packet :=
  ⟨runExpectedGlobal, .expected resultExpectedGlobal, none⟩
private def certExpectedGlobal := checked requestTextExpectedGlobal packetTextExpectedGlobal requestExpectedGlobal packetExpectedGlobal
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def requestTextUnresolvedGlobal := include_str "../../fixtures/discovery_significance/unresolved-global-request.json"
private def packetTextUnresolvedGlobal := include_str "../../fixtures/discovery_significance/unresolved-global-result.json"
private def requestUnresolvedGlobal : Declaration :=
  ⟨originals, refRoster, [cellFirst, cellSecond], .global, observedMode, 1, (1 / 5)⟩
private def rowUnresolvedGlobalFirst : Row :=
  ⟨cellFirst, refUnresolvedGlobalCapture0, 5, 6, .computed refUnresolvedGlobalOutput0 (1)⟩
private def rowUnresolvedGlobalSecond : Row :=
  ⟨cellSecond, refUnresolvedGlobalCapture1, 6, 7, .unavailable refFailedMeasurement⟩
private def runUnresolvedGlobal : Run :=
  ⟨requestUnresolvedGlobal, refUnresolvedGlobalRun, observedMode, 4, 10, [rowUnresolvedGlobalFirst, rowUnresolvedGlobalSecond]⟩
private def packetUnresolvedGlobal : Packet :=
  ⟨runUnresolvedGlobal, .unresolved refFailedMeasurement, none⟩
private def certUnresolvedGlobal := checked requestTextUnresolvedGlobal packetTextUnresolvedGlobal requestUnresolvedGlobal packetUnresolvedGlobal
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def replayPacket (request packet : String) : Except Failure Packet :=
  (replay (raw request) (raw packet) limits).map Certificate.packet
#guard (replayPacket requestTextObservedLocal packetTextObservedLocal).toOption == some packetObservedLocal
#guard (replayPacket requestTextObservedGlobal packetTextObservedGlobal).toOption == some packetObservedGlobal
#guard (replayPacket requestTextGlobalStrict packetTextGlobalStrict).toOption == some packetGlobalStrict
#guard (replayPacket requestTextObservedReviewed packetTextObservedReviewed).toOption == some packetObservedReviewed
#guard (replayPacket requestTextExpectedGlobal packetTextExpectedGlobal).toOption == some packetExpectedGlobal
#guard (replayPacket requestTextUnresolvedGlobal packetTextUnresolvedGlobal).toOption == some packetUnresolvedGlobal

private def leftEvent : Set I := {world | (world : ℝ) ≤ 1 / 10}
private def rightEvent : Set I := {world | (world : ℝ) ≤ 9 / 10}ᶜ

private theorem leftMeasured : MeasurableSet leftEvent := measurableSet_le measurable_subtype_coe measurable_const
private theorem rightMeasured : MeasurableSet rightEvent :=
  (measurableSet_le measurable_subtype_coe measurable_const).compl

private theorem leftMass : UniformUnit.law.real leftEvent = 1 / 10 :=
  UniformUnit.threshold_mass _ (by norm_num) (by norm_num)

private theorem rightMass : UniformUnit.law.real rightEvent = 1 / 10 := by
  let lower : Set I := {world | (world : ℝ) ≤ 9 / 10}
  have measured : MeasurableSet lower := measurableSet_le measurable_subtype_coe measurable_const
  have mass : UniformUnit.law.real lower = 9 / 10 :=
    UniformUnit.threshold_mass _ (by norm_num) (by norm_num)
  have total := measureReal_add_measureReal_compl (μ := UniformUnit.law) measured
  rw [measureReal_univ_eq_one, mass] at total
  change UniformUnit.law.real lowerᶜ = _
  linarith

private theorem distinctEvents : refSecondEvent ≠ refFirstEvent := by decide

private def resolve (nuisance : Bool) (event : SourceIndex) : Set I :=
  if event = refFirstEvent then (if nuisance then rightEvent else leftEvent)
  else if event = refSecondEvent then (if nuisance then leftEvent else rightEvent)
  else ∅

private theorem eventMeasured (nuisance : Bool) (event : SourceIndex) : MeasurableSet (resolve nuisance event) := by
  unfold resolve
  split_ifs <;> first | exact leftMeasured | exact rightMeasured | exact MeasurableSet.empty

private theorem registeredTailMass (nuisance : Bool) (event : SourceIndex)
    (named : event = refFirstEvent ∨ event = refSecondEvent) :
    UniformUnit.law.real (resolve nuisance event) = 1 / 10 := by
  rcases named with rfl | rfl <;> cases nuisance <;> simp [resolve, distinctEvents, leftMass, rightMass]

private theorem unionMass : UniformUnit.law.real (leftEvent ∪ rightEvent) = 1 / 5 := by
  have separate : Disjoint leftEvent rightEvent := by
    rw [Set.disjoint_left]
    intro world left right
    change (world : ℝ) ≤ 1 / 10 at left
    change ¬ (world : ℝ) ≤ 9 / 10 at right
    exact right (left.trans (by norm_num))
  rw [measureReal_union separate rightMeasured, leftMass, rightMass]
  norm_num

theorem both_nuisance_modes_keep_local_and_global_tail_distinct (nuisance : Bool) :
    UniformUnit.law.real (resolve nuisance refFirstEvent) = 1 / 10 ∧
      UniformUnit.law.real (resolve nuisance refFirstEvent ∪ resolve nuisance refSecondEvent) = 1 / 5 := by
  refine ⟨registeredTailMass nuisance _ (Or.inl rfl), ?_⟩
  cases nuisance
  · simpa [resolve, distinctEvents] using unionMass
  · simpa [resolve, distinctEvents, Set.union_comm] using unionMass

private noncomputable def booleanScore (nuisance : Bool) (cell : Cell) (world : I) : ℝ := by
  classical
  exact if world ∈ resolve nuisance cell.event then 1 else 0

private def tail {requestBytes packetBytes : List UInt8} (cert : Certificate requestBytes packetBytes limits)
    (description : ObservedProjection) (valid : description.Valid cert.selected cert.packet.run) :
    TailReport cert.selected cert.packet.run where
  valid_request := cert.valid_request
  valid_run := cert.valid_run
  estimates := description.estimates
  exact_rows := valid.2.1
  complete := fun estimate present => (valid.2.2.1 estimate present).1
  valid_numeric := fun estimate present => (valid.2.2.1 estimate present).2
  allocation := description.allocation
  allocation_valid := valid.2.2.2.1
  dependence_exact := valid.2.2.2.2.1
  exact_events := valid.2.2.2.2.2.1

private def localTail := tail certObservedLocal resultObservedLocal (by decide +kernel)
private def globalTail := tail certObservedGlobal resultObservedGlobal (by decide +kernel)
private def reviewedTail := tail certObservedReviewed resultObservedReviewed (by decide +kernel)

private noncomputable def nullLaw (allocation : DependentRiskSource.Declaration)
    (support : ∀ ticket ∈ allocation.marginals,
      (ticket.event = refFirstEvent ∨ ticket.event = refSecondEvent) ∧ ticket.risk = 1 / 10)
    (nuisance : Bool) : DependentRiskSource.Interpretation (Ω := I) allocation where
  lawOriginal := allocation.law
  exact_law := rfl
  law := UniformUnit.law
  probability := inferInstance
  event := resolve nuisance
  measurable_events := fun event _ => eventMeasured nuisance event
  marginals := by
    intro ticket present
    have allowed := support ticket present
    refine ⟨?_⟩
    rw [registeredTailMass nuisance _ allowed.1, allowed.2]
    norm_num

private noncomputable def nullMeaning {request : Declaration} {run : Run} (tail : TailReport request run)
    (registeredCells : ∀ cell ∈ request.selectedCells, cell.direction = .upper ∧ cell.threshold = 1)
    (tickets : ∀ ticket ∈ tail.allocation.marginals,
      (ticket.event = refFirstEvent ∨ ticket.event = refSecondEvent) ∧ ticket.risk = 1 / 10)
    (arithmetic : ∀ estimate ∈ tail.estimates,
      (estimate.row.cell.event = refFirstEvent ∨ estimate.row.cell.event = refSecondEvent) ∧
      estimate.estimatedProbability = 9 / 100 ∧ estimate.numericError = 1 / 100) :
    NullMeaning Bool I tail where
  nullOriginal := request.originals.nullHypothesis
  null_exact := rfl
  nuisanceOriginal := request.originals.nuisanceClass
  nuisance_exact := rfl
  statisticOriginal := request.originals.statistic
  statistic_exact := rfl
  calibrationOriginal := request.originals.calibration
  calibration_exact := rfl
  nuisances := Set.univ
  nonempty := ⟨false, Set.mem_univ _⟩
  hypothesisLaw := fun nuisance => nullLaw tail.allocation tickets nuisance.val
  statistic := fun cell nuisance => booleanScore nuisance.val cell
  event_exact := by
    classical
    intro nuisance cell included
    obtain ⟨direction, threshold⟩ := registeredCells cell included
    ext world
    change world ∈ resolve nuisance.val cell.event ↔
      cell.direction.Crosses (cell.threshold : ℝ) (booleanScore nuisance.val cell world)
    rw [direction, threshold]
    unfold TailDirection.Crosses booleanScore
    split_ifs <;> norm_num [*]
  numeric_exact := by
    intro estimate present nuisance
    have facts := arithmetic estimate present
    change |UniformUnit.law.real (resolve nuisance.val estimate.row.cell.event) -
      (estimate.estimatedProbability : ℝ)| ≤ (estimate.numericError : ℝ)
    rw [registeredTailMass nuisance.val _ facts.1, facts.2.1, facts.2.2]
    norm_num

private noncomputable def localMeaning : NullMeaning Bool I localTail :=
  nullMeaning localTail (by decide +kernel) (by decide +kernel) (by decide +kernel)
private noncomputable def globalMeaning : NullMeaning Bool I globalTail :=
  nullMeaning globalTail (by decide +kernel) (by decide +kernel) (by decide +kernel)
private noncomputable def reviewedMeaning : NullMeaning Bool I reviewedTail :=
  nullMeaning reviewedTail (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def observed {requestBytes packetBytes : List UInt8} (cert : Certificate requestBytes packetBytes limits)
    (mode : cert.selected.mode = .observed refObservation refAcquisition refRelease 3)
    (analysis : SourceIndex) (origin : ObservationOrigin refObservation refAcquisition refRelease) :
    ObservedEvidence cert.selected cert.packet.run :=
  ⟨refObservation, refAcquisition, refRelease, 3, mode, cert.valid_run, analysis, origin⟩

private def modelLocal := observed certObservedLocal rfl refObservedLocalAnalysis (.publishedModelReplay refPublicModelArchive)
private def modelGlobal := observed certObservedGlobal rfl refObservedGlobalAnalysis (.publishedModelReplay refPublicModelArchive)

private def reviewedWitness : AcquisitionWitness refObservation refAcquisition refRelease :=
  ⟨refCollector, refOperator, refReviewer, by decide, by decide, by decide,
    refCustody, refReview, refObservation, refAcquisition, refRelease, rfl, rfl, rfl⟩

private def modelReviewed :=
  observed certObservedReviewed rfl refObservedReviewedAnalysis (.independentlyAcquired reviewedWitness)

private def localClaim : ObservedSignificance modelLocal localTail :=
  .singleCell refFirstCell rfl estimateObservedLocalFirst (by simp [localTail, tail, resultObservedLocal])
    (by decide +kernel) (by decide +kernel)

private def globalClaim : ObservedSignificance modelGlobal globalTail :=
  .fullSearch rfl ⟨rowObservedGlobalFirst, by
      change rowObservedGlobalFirst ∈ [rowObservedGlobalFirst, rowObservedGlobalSecond]
      exact List.mem_cons_self, by decide +kernel⟩ (by decide +kernel)

private def reviewedClaim : ObservedSignificance modelReviewed reviewedTail :=
  .singleCell refFirstCell rfl estimateObservedReviewedFirst (by simp [reviewedTail, tail, resultObservedReviewed])
    (by decide +kernel) (by decide +kernel)

theorem exact_local_observed_original_has_registered_size (nuisance : localMeaning.nuisances) :
    Risk.Bound UniformUnit.law (localClaim.referenceEvent localMeaning nuisance) (1 / 10) := by
  have bound := (certObservedLocal.conditional_observed_significance localClaim localMeaning rfl
    (by decide +kernel) rfl nuisance).2.2.2
  change Risk.Bound UniformUnit.law (localClaim.referenceEvent localMeaning nuisance) ((1 / 10 : ℚ) : ℝ) at bound
  norm_num at bound
  exact bound

theorem exact_global_observed_original_uses_full_family (nuisance : globalMeaning.nuisances) :
    Risk.Bound UniformUnit.law (globalClaim.referenceEvent globalMeaning nuisance) (1 / 5) ∧
    resultObservedLocal.tailUpper < resultObservedGlobal.tailUpper ∧ resultGlobalStrict.significant = false := by
  have bound := (certObservedGlobal.conditional_observed_significance globalClaim globalMeaning rfl
    (by decide +kernel) rfl nuisance).2.2.2
  change Risk.Bound UniformUnit.law (globalClaim.referenceEvent globalMeaning nuisance) ((1 / 5 : ℚ) : ℝ) at bound
  norm_num at bound
  exact ⟨bound, by decide +kernel, rfl⟩

theorem reviewed_observation_keeps_its_own_acquisition_roles (nuisance : reviewedMeaning.nuisances) :
    modelReviewed.origin.authority = .reviewedAcquisition ∧ modelLocal.origin.authority = .analyticalArchive ∧
      Risk.Bound UniformUnit.law (reviewedClaim.referenceEvent reviewedMeaning nuisance) (1 / 10) := by
  have bound := (certObservedReviewed.conditional_observed_significance reviewedClaim reviewedMeaning rfl
    (by decide +kernel) rfl nuisance).2.2.2
  change Risk.Bound UniformUnit.law (reviewedClaim.referenceEvent reviewedMeaning nuisance) ((1 / 10 : ℚ) : ℝ) at bound
  norm_num at bound
  exact ⟨rfl, rfl, bound⟩

private noncomputable def alternativeScore (cell : Cell) (world : I) : ℝ :=
  if cell.original = refFirstCell then (if (world : ℝ) ≤ 3 / 4 then 1 else 0) else 0

private theorem alternativeDetection :
    {world : I | ∃ cell ∈ requestExpectedGlobal.selectedCells,
      cell.direction.Crosses (cell.threshold : ℝ) (alternativeScore cell world)} =
      ({world : I | (world : ℝ) ≤ 3 / 4} : Set I) := by
  ext world
  constructor
  · rintro ⟨cell, present, hits⟩
    change cell ∈ [cellFirst, cellSecond] at present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl
    · change (world : ℝ) ≤ 3 / 4
      by_contra late
      norm_num [alternativeScore, cellFirst, TailDirection.Crosses, late] at hits
    · have distinct : refSecondCell ≠ refFirstCell := by decide
      norm_num [alternativeScore, cellSecond, TailDirection.Crosses, distinct] at hits
  · intro inside
    have threshold : (world : ℝ) ≤ 3 / 4 := inside
    refine ⟨cellFirst, ?_, ?_⟩
    · change cellFirst ∈ [cellFirst, cellSecond]
      simp
    · norm_num [alternativeScore, cellFirst, TailDirection.Crosses, threshold]

private noncomputable def anticipated : ExpectedPerformance I requestExpectedGlobal runExpectedGlobal where
  design := refDesign
  simulator := refSimulator
  alternativeLaw := refAlternativeLaw
  exact_mode := rfl
  valid_run := certExpectedGlobal.valid_run
  computation := refExpectedGlobalComputation
  law := UniformUnit.law
  probability := inferInstance
  statistic := alternativeScore
  estimate := 3 / 4
  numericError := 0
  error := by
    rw [alternativeDetection, UniformUnit.threshold_mass _ (by norm_num) (by norm_num)]
    norm_num

theorem expected_original_carries_alternative_detection_probability :
    resultExpectedGlobal.band.Contains (UniformUnit.law.real anticipated.detects) :=
  (certExpectedGlobal.expected_detection anticipated rfl (by decide +kernel)).2

private def competing {request : Declaration} {run : Run} (observed : ObservedEvidence request run)
    (selection competingClass adequacy prediction : SourceIndex) (rivalFits : Bool) :
    EntityProblem Bool Bool observed :=
  ⟨selection, competingClass, adequacy, observed.measurement, rfl, prediction,
    ⟨Set.univ, fun model => !model || rivalFits, {true}⟩, fun model => if model then refEntityB else refEntityA⟩

private def reviewedProblem :=
  competing modelReviewed refObservedReviewedEntitySelection refObservedReviewedCompetingClass refObservedReviewedAdequacy
    refObservedReviewedPredictionRule false

private def archivedProblem :=
  competing modelGlobal refObservedGlobalEntitySelection refObservedGlobalCompetingClass refObservedGlobalAdequacy
    refObservedGlobalPredictionRule true

private def uniqueEntity : Identification reviewedProblem refEntityA where
  discriminationOriginal := refObservedReviewedDiscrimination
  separate_claim := by decide
  consistent := ⟨false, by exact ⟨Set.mem_univ _, by simp [reviewedProblem, competing]⟩⟩
  agrees := by
    intro model fits
    cases model
    · rfl
    · have absence : false ∈ ({true} : Set Bool) := fits.2
      simp at absence

private def rivalEntity : Ambiguity archivedProblem where
  rivalOriginal := refObservedGlobalRival
  first := false
  second := true
  first_fits := ⟨Set.mem_univ _, by simp [archivedProblem, competing]⟩
  second_fits := ⟨Set.mem_univ _, by simp [archivedProblem, competing]⟩
  distinct_identity := by decide

theorem identified_original_needs_its_separate_exact_class :
    reviewedProblem.possibleIdentities = {refEntityA} :=
  (certObservedReviewed.identified_scope uniqueEntity (by decide +kernel)).2

theorem global_significance_preserves_compatible_rival_entities :
    resultObservedGlobal.significant = true ∧ ∀ entity, ¬ Nonempty (Identification archivedProblem entity) :=
  ⟨rfl, (certObservedGlobal.ambiguous_scope rivalEntity (by decide +kernel)).2⟩

theorem unresolved_original_still_retains_both_registered_rows :
    packetUnresolvedGlobal.run.rows.map Row.cell = [cellFirst, cellSecond] ∧
      packetUnresolvedGlobal.result = .unresolved refFailedMeasurement ∧
      rowUnresolvedGlobalSecond.disposition = .unavailable refFailedMeasurement :=
  ⟨Run.global_retains_the_entire_registered_search certUnresolvedGlobal.valid_run rfl, rfl, rfl⟩

private def refusal (value : Except Failure α) : Option Failure :=
  match value with
  | .ok _ => none
  | .error reason => some reason

private def native (requestText packetText : String) (expected : Packet) : Except Failure Unit := do
  let certificate ← replay (raw requestText) (raw packetText) limits
  let _ ← certificate.bindNative expected.result expected.entity
  return ()

private def pin (source : SourceIndex) : String :=
  r#"{"bytes":"# ++ toString source.bytes ++ r#","sha256":""# ++ source.digest ++ "\"}"

private def bodyBetween (text start finish : String) : String :=
  match text.splitOn start with
  | [_, tail] =>
    match tail.splitOn finish with
    | [body, _] => body
    | _ => ""
  | _ => ""

private def swapResult (packet alternate : String) : String :=
  let own := bodyBetween packet "\"result\":" ",\"run\":"
  let foreign := bodyBetween alternate "\"result\":" ",\"run\":"
  packet.replace ("\"result\":" ++ own ++ ",\"run\":") ("\"result\":" ++ foreign ++ ",\"run\":")

private def entityBody (text : String) : String :=
  match text.splitOn ",\"format\":\"geolean-discovery-result/1\"" with
  | [entity, _] => entity.drop "{\"entity\":".length
  | _ => ""

private def dropSecondSearchRow : String :=
  let body := bodyBetween packetTextObservedGlobal "\"rows\":[" "],\"selected\":"
  let separator := "},{\"available_at\":"
  match body.splitOn separator with
  | [firstRow, _] =>
    packetTextObservedGlobal.replace ("\"rows\":[" ++ body ++ "],\"selected\":")
      ("\"rows\":[" ++ firstRow ++ "}],\"selected\":")
  | _ => ""

#guard (native requestTextObservedReviewed packetTextObservedReviewed packetObservedReviewed).toOption == some ()
#guard refusal (replayPacket (requestTextObservedLocal.replace "geolean-discovery-request/1"
  "geolean-discovery-request/9") packetTextObservedLocal) == some .requestRejected
#guard refusal (replayPacket requestTextObservedLocal (packetTextObservedLocal.replace
  "\"entity\":null" "\"entity\":null,\"entity\":null")) == some .packetRejected
#guard refusal (replayPacket (requestTextObservedLocal.replace
  ("\"cell\":" ++ pin refFirstCell) ("\"cell\":" ++ pin refAlternative)) packetTextObservedLocal) == some .invalidRequest
#guard refusal (replayPacket (requestTextObservedGlobal.replace "\"alpha\":\"1/5\"" "\"alpha\":\"2/1\"")
  packetTextObservedGlobal) == some .invalidRequest
#guard refusal (replayPacket (requestTextObservedGlobal.replace
  ("\"original\":" ++ pin refSecondCell) ("\"original\":" ++ pin refFirstCell))
  packetTextObservedGlobal) == some .invalidRequest

#guard refusal (replayPacket requestTextObservedGlobal packetTextObservedLocal) == some .invalidRun
#guard refusal (replayPacket requestTextObservedGlobal
  (packetTextObservedGlobal.replace (pin refNull) (pin refAlternative))) == some .invalidRun
#guard refusal (replayPacket requestTextObservedGlobal
  (packetTextObservedGlobal.replace (pin refCalibration) (pin refFirstWarrant))) == some .invalidRun
#guard refusal (replayPacket requestTextObservedGlobal
  (packetTextObservedGlobal.replace (pin refNuisanceClass) (pin refSimulator))) == some .invalidRun
#guard refusal (replayPacket requestTextObservedGlobal
  (packetTextObservedGlobal.replace "\"available_at\":7" "\"available_at\":11")) == some .invalidRun
#guard refusal (replayPacket requestTextObservedGlobal
  (packetTextObservedGlobal.replace "\"first_open\":4" "\"first_open\":2")) == some .invalidRun
#guard refusal (replayPacket requestTextObservedGlobal dropSecondSearchRow) == some .invalidRun
#guard refusal (replayPacket requestTextObservedGlobal
  (packetTextObservedGlobal.replace (pin refObservedGlobalCapture1) (pin refObservedGlobalCapture0))) == some .invalidRun

#guard refusal (replayPacket requestTextObservedGlobal
  (swapResult packetTextObservedGlobal packetTextExpectedGlobal)) == some .invalidResult
#guard refusal (replayPacket requestTextExpectedGlobal
  (swapResult packetTextExpectedGlobal packetTextObservedGlobal)) == some .invalidResult
#guard refusal (replayPacket requestTextObservedGlobal
  (packetTextObservedGlobal.replace "\"tail_upper\":\"1/5\"" "\"tail_upper\":\"1/10\"")) == some .invalidResult
#guard refusal (replayPacket requestTextGlobalStrict
  (packetTextGlobalStrict.replace "\"significant\":false" "\"significant\":true")) == some .invalidResult
#guard refusal (replayPacket requestTextObservedLocal
  (packetTextObservedLocal.replace "\"numeric_error\":\"1/100\"" "\"numeric_error\":\"-1/100\"")) == some .invalidResult
#guard refusal (replayPacket requestTextExpectedGlobal
  (packetTextExpectedGlobal.replace "\"upper\":\"3/4\"" "\"upper\":\"7/8\"")) == some .invalidResult
#guard refusal (replayPacket requestTextObservedReviewed
  (packetTextObservedReviewed.replace (pin refReviewer) (pin refCollector))) == some .invalidResult
#guard refusal (replayPacket requestTextObservedReviewed (packetTextObservedReviewed.replace
  ("\"review\":" ++ pin refReview ++ ",\"reviewer\":" ++ pin refReviewer)
  ("\"review\":" ++ pin refReview ++ ",\"reviewer\":" ++ pin refOperator))) == some .invalidResult

#guard refusal (replayPacket requestTextExpectedGlobal
  (packetTextExpectedGlobal.replace "\"entity\":null" ("\"entity\":" ++ entityBody packetTextObservedReviewed)))
  == some .invalidEntity
#guard refusal (replayPacket requestTextObservedReviewed (packetTextObservedReviewed.replace
  (pin refObservedReviewedDiscrimination) (pin refObservedReviewedAnalysis))) == some .invalidEntity
#guard refusal (replayPacket requestTextObservedGlobal
  (packetTextObservedGlobal.replace (pin refEntityB) (pin refEntityA))) == some .invalidEntity
#guard refusal (native requestTextObservedGlobal (packetTextObservedGlobal.replace
  (pin refObservedGlobalCompetingClass) (pin refObservedReviewedCompetingClass)) packetObservedGlobal)
  == some .nativeEntityMismatch
#guard refusal (native requestTextObservedLocal (packetTextObservedLocal.replace
  (pin refObservedLocalTail0) (pin refObservedReviewedTail0)) packetObservedLocal) == some .nativeResultMismatch

#print axioms both_nuisance_modes_keep_local_and_global_tail_distinct
#print axioms exact_local_observed_original_has_registered_size
#print axioms exact_global_observed_original_uses_full_family
#print axioms reviewed_observation_keeps_its_own_acquisition_roles
#print axioms expected_original_carries_alternative_detection_probability
#print axioms identified_original_needs_its_separate_exact_class
#print axioms global_significance_preserves_compatible_rival_entities
#print axioms unresolved_original_still_retains_both_registered_rows

end GeoLean.DiscoverySignificanceFixture

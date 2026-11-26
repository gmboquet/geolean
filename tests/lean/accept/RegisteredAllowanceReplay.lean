import GeoLean.Validation.RegisteredAllowanceCustody

namespace GeoLean.RegisteredAllowanceFixture

open GeoLean.Wire (Limits)
open GeoLean.General (SourceIndex)
open GeoLean.Validation
open RegisteredAllowanceCriteria (Scope Decision)
open RegisteredAllowanceOriginals
open SharedBiasOriginals (Document)

private def limits : Limits := {bytes := 65536}
private def raw (text : String) := text.toUTF8.data.toList

private def protocol : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/context/protocol.json"),
    ⟨"sha256:adb1b6864beca8a009755765cb8dfe8765b401841a6799b1553d6ec7ee3c5f3a", 114⟩⟩

private def candidate : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/context/candidate.json"),
    ⟨"sha256:c3c772541d807da02b306a6f3bcae1677a8aab62a88060fecb30ab8c31aea81b", 111⟩⟩

private def quantity : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/context/quantity.json"),
    ⟨"sha256:aa59e6b80dfe6538379806ea4507a268b800f79a9e6afc27b7ca5d5022c02b48", 103⟩⟩

private def unit : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/context/kilogram.json"),
    ⟨"sha256:668a8dd12ec3d1f7db4e7327fc7dfc5ada2438a9f66a9bdafd86f225978f4cdd", 85⟩⟩

private def footprint : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/context/reach.json"),
    ⟨"sha256:ebb3877837633d184aee9242c131e4a3c39dc844927b284448618fabc14bafc5", 130⟩⟩

private def clock : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/context/clock.json"),
    ⟨"sha256:0ce56fb297dbde6f62f617e828726acc7df686f7583c64b584d2d43cf56802b3", 112⟩⟩

private def originalPartition : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/context/original-partition.json"),
    ⟨"sha256:a16140cf03c16cb7cd8f90c983ea9acdced097de44a47b32b204aee507c1d3b2", 110⟩⟩

private def revisedPartition : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/context/revised-partition.json"),
    ⟨"sha256:45645329f198c571f244742b92b38f4f3b095276cb6913f5d40cbe16778ad93f", 111⟩⟩

private def fitGroup : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/context/fit-group.json"),
    ⟨"sha256:1d0af56d7407e4be1f5e7e7fa7247d8a797849117faf66a66d1ac069ace1c55f", 105⟩⟩

private def originalGroup : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/context/original-group.json"),
    ⟨"sha256:2532529baf3773174fceb1301762b1a03913179d425755e36dc53584b3ea0ef8", 116⟩⟩

private def revisedGroup : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/context/revised-group.json"),
    ⟨"sha256:2810d6d9a9000eca2fb76e0d78fd659a5646a74ea9defd36e2ecfb2e5deedef8", 116⟩⟩

private def sensor : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/context/sensor.json"),
    ⟨"sha256:9aae24f762a716be3dc698a507e76c0ebb1d36718a91ebcf5d84739e341f725a", 121⟩⟩

private def transfer : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/context/transfer.json"),
    ⟨"sha256:4fb5a0d4fcbb59d58bdf27e11a5f063409c10de6e639c5c3bc0d9c1c90147f45", 125⟩⟩

private def toleranceNote : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/context/tolerance.json"),
    ⟨"sha256:e8f73c9959b2dd8b5b2309a6ab5460a403e6fca098302980a7c148daceaab1a8", 109⟩⟩

private def thresholdNote : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/context/threshold.json"),
    ⟨"sha256:297c8476658b470cf66466d8fef6bbdb30db7596f92512e5546670230750cf91", 112⟩⟩

private def law : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/context/law.json"),
    ⟨"sha256:dfdafad562ad42da5145509714a246871f1b6ee1108024b5f7979226d8f4446d", 139⟩⟩

private def event : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/context/event.json"),
    ⟨"sha256:659b28967e40d2719238dbb31e11454967ad3645e9ef7ee1554840979694f1e4", 128⟩⟩

private def marginal : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/context/marginal.json"),
    ⟨"sha256:dc807ced4423dd1fb15d3809775a1cd6035b99cb12a93ce3824cf2d30def7b0d", 121⟩⟩

private def originalPlan : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/original/evaluation.json"),
    ⟨"sha256:53b5e11927a0e1320cde8ab8f62b8f0169b2fb7e619cd89681a57946ed97b079", 1066⟩⟩

private def originalBasis : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/original/basis.json"),
    ⟨"sha256:bea78ec9b3eaf9d50844e2de9acd5cff95af1a9d1bdf27775395b68c718012df", 1491⟩⟩

private def originalAdoption : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/original/adoption.json"),
    ⟨"sha256:6b183058ed0a83ccb14c3faa730e890eb1914e10c7af25111bdf5a91a130f91b", 1521⟩⟩

private def originalForecast : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/original/forecast.json"),
    ⟨"sha256:606cae0476a38e7fbb73609acd2b1ae1bdb3add4a95abd225d7cf8529386079d", 850⟩⟩

private def rejectedRelease : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/original/release-rejected.json"),
    ⟨"sha256:ace4b18e2b68dbc99df7ae8ae8fd328f5f1235442518152e9ecedbf67137d73b", 1097⟩⟩

private def unresolvedRelease : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/original/release-unresolved.json"),
    ⟨"sha256:49438e696a54c1cce7f6fd440ebcc35ce9d37f046a68a45fa29d45a75e9c6005", 1097⟩⟩

private def missingRelease : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/original/release-missing.json"),
    ⟨"sha256:a8bd00e14e136a1679202aadab623e59816e461a6744e0388252dc36c39fb246", 1072⟩⟩

private def thresholdRelease : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/original/release-threshold-equality.json"),
    ⟨"sha256:805fed5ca5ea73c97afad21ab7b8ddd567fdf2675464cab27ddfc5be48fd5898", 1097⟩⟩

private def revisedPlan : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/revised/evaluation.json"),
    ⟨"sha256:58f06d5fc7121d22b418f97717a3a14e76abdd5316c10c3cd5f946176ca35232", 1067⟩⟩

private def revisedBasis : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/revised/basis.json"),
    ⟨"sha256:b184d08ea8ec928923bf1a84148ae57a5d77b25af7e79c07c9bee16508c9e224", 1920⟩⟩

private def revisedAdoption : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/revised/adoption.json"),
    ⟨"sha256:09f885aa729d8071db05fc49c104ef6298a00dc0cea06764512f54c2ac06205d", 2608⟩⟩

private def revisedForecast : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/revised/forecast.json"),
    ⟨"sha256:ad852b9b377e345b1055ac961a226970c6ac80bbf41a96ff585085dbbc78742c", 850⟩⟩

private def revisedRelease : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/revised/release.json"),
    ⟨"sha256:31b52a28bfa483637c7177d9a7f90aeef1b65c13db13cb5bdf10c1af9591c15e", 1097⟩⟩

private def originalScope : Scope :=
  ⟨candidate.measured, quantity.measured, unit.measured, footprint.measured, clock.measured, originalPartition.measured⟩

private def revisedScope : Scope :=
  {originalScope with partition := revisedPartition.measured}

private def originalApproval : Approval :=
  ⟨originalAdoption.measured, ⟨protocol.measured, originalPlan.measured, 10, 15, none⟩, originalScope⟩

private def revisedApproval : Approval :=
  ⟨revisedAdoption.measured, ⟨protocol.measured, revisedPlan.measured, 25, 30, some originalAdoption.measured⟩, revisedScope⟩

private def originalBacking := [sensor, transfer, toleranceNote, thresholdNote]

private def revisedBacking := [law, event, marginal, law, event, marginal, toleranceNote, thresholdNote]

private def originalRaw : Intake :=
  ⟨originalApproval, originalAdoption, originalBasis, originalBacking, originalPlan⟩

private def revisedRaw : Intake :=
  ⟨revisedApproval, revisedAdoption, revisedBasis, revisedBacking, revisedPlan⟩

private def selection (approval : Approval) (forecast release : Document) (issued available : Nat) : Selection :=
  ⟨approval.original, approval.header.evaluation, ⟨forecast.measured, issued⟩, ⟨release.measured, available⟩⟩

private def result {attempt past} (lineage : Lineage attempt past) (selected : Selection)
    (forecast release : Document) : Option (Decision × Option AdoptedValidationSource.Band) := do
  let permit ← (admitOutcome lineage selected).toOption
  let checked ← (score permit forecast release).toOption
  return (checked.decision, checked.excess)

private def originalResult (release : Document) : Option (Decision × Option AdoptedValidationSource.Band) := do
  let attempt ← (prepare originalRaw limits).toOption
  let lineage ← (beginLineage attempt).toOption
  result lineage (selection originalApproval originalForecast release 12 16) originalForecast release

#guard originalResult rejectedRelease == some (.rejected, some (2, 3))
#guard originalResult unresolvedRelease == some (.unresolved, some (0, 2))
#guard originalResult missingRelease == some (.unresolved, none)
#guard originalResult thresholdRelease == some (.within, some (0, 1))

private def checkedRevision :
    Option (Decision × Option AdoptedValidationSource.Band × ℚ × ℚ) := do
  let previous ← (prepare originalRaw limits).toOption
  let before ← (beginLineage previous).toOption
  let revised ← (prepare revisedRaw limits).toOption
  let lineage ← (extendLineage before revised).toOption
  let (verdict, band) ← result lineage (selection revisedApproval revisedForecast revisedRelease 28 31)
    revisedForecast revisedRelease
  let risk ← revised.adoption.decoded.val.risk
  let _ ← if risk.uses.length = 2 ∧ risk.marginals.length = 1 then some () else none
  return (verdict, band, risk.total, risk.report.successLower)

#guard checkedRevision == some (.within, some (0, 0), 1/10, 9/10)


private def standardDeviation : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/controls/standard-deviation.json"),
    ⟨"sha256:87e3460b218744db9e40242a95ea7c44fbbebfefda0a83d601555257b5e7132d", 1511⟩⟩

private def negativeTolerance : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/controls/negative-tolerance.json"),
    ⟨"sha256:bd92488504da57877cbc684389fb341f17bbb513f6e92ca1f5fe985a6594648e", 1522⟩⟩

private def lateAdoption : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/controls/late-adoption.json"),
    ⟨"sha256:c1d93d1339e9a4845129d6c0dbca9beb65ba1bff397af0e6d648fabb1a34cf9c", 1521⟩⟩

private def lateBasis : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/controls/late-basis.json"),
    ⟨"sha256:2d5ec7305a9639543164e2616d4c1e202c569ca9743401e356cdf177c25349ad", 1492⟩⟩

private def lateBasisAdoption : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/controls/late-basis-adoption.json"),
    ⟨"sha256:154f407870746bcf6a754f5ab7e7bd79a8f913b2ea6cf387e9469b406af53dab", 1521⟩⟩

private def wrongBasis : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/controls/wrong-basis.json"),
    ⟨"sha256:ead1705116c0518874646317991faa3fd37ab3ee333171c247591bb096be5e69", 1491⟩⟩

private def wrongBasisAdoption : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/controls/wrong-basis-adoption.json"),
    ⟨"sha256:c4a69081f5c56bdbfbdafef881bbb5db05808e586bfeb7d8817df2903a7f829e", 1521⟩⟩

private def otherLaw : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/controls/other-law.json"),
    ⟨"sha256:9f357a0b35cd7c8726f657eedb9334765b3e5f1aaee2ea09bdffb811a302bdc8", 124⟩⟩

private def foreignRisk : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/controls/foreign-risk.json"),
    ⟨"sha256:2867623ada4964e97f960b6c51611bae7bccf2b7f06a0edfc849867fff5c08ec", 2608⟩⟩

private def duplicateMarginals : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/controls/duplicate-marginals.json"),
    ⟨"sha256:45836ebc116db0acaaaad24689c25e344d1ea0e4aefa58ad89148a9503ece767", 2836⟩⟩

private def latePlan : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/controls/late-plan.json"),
    ⟨"sha256:b560c4175acc4f3581c0e9e4f0683cee6a1d940eccb8b1e41ef3a69607197019", 1067⟩⟩

private def latePlanAdoption : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/controls/late-plan-adoption.json"),
    ⟨"sha256:6eb3268eb8dc4a344d95031a3c52c924e086a1cb0d6c049b9a37cea6a2f793fd", 1521⟩⟩

private def overlapPlan : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/controls/overlap-plan.json"),
    ⟨"sha256:b3b8b92334e15eddc528021c753f6027528a17ae7194f670c07d11d7293c0dc1", 1066⟩⟩

private def overlapPlanAdoption : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/controls/overlap-plan-adoption.json"),
    ⟨"sha256:7f582ae8e658b3c642962ece595fc450e58c07bd1d44f44ad49d0f50703bd59a", 1521⟩⟩

private def emptyPlan : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/controls/empty-plan.json"),
    ⟨"sha256:8e1741a42dc521b6ac051432dde312d00f11a1a0d579928d780650f8b9b52bfc", 970⟩⟩

private def emptyPlanAdoption : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/controls/empty-plan-adoption.json"),
    ⟨"sha256:63b342eaea62c64738f79b5dc1cb1bb9f43d70c699a868b90b77e78a7b343099", 1520⟩⟩

private def duplicatePlan : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/controls/duplicate-plan.json"),
    ⟨"sha256:72dea79673add71ac4db1febca5bf4289689cb95ed54867b3be17eb344056e8a", 1163⟩⟩

private def duplicatePlanAdoption : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/controls/duplicate-plan-adoption.json"),
    ⟨"sha256:c4ffa0c8b412d9b63c31ec5c2f276e59057a53699d28d829e532553cb7c41aa7", 1521⟩⟩

private def reusedRevisionPlan : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/controls/reused-revision-plan.json"),
    ⟨"sha256:29f69a32f5e22bd7f2bd691f55ca4d3b5a41e13f76cc8ac103a0385fcde68e2a", 1067⟩⟩

private def reusedRevisionAdoption : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/controls/reused-revision-adoption.json"),
    ⟨"sha256:58ba5b8fcde719d7bad202e88a4d09418921cd8f0d12b88d8cc89fe4be6913c2", 2608⟩⟩

private def foreignPredecessor : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/controls/foreign-predecessor.json"),
    ⟨"sha256:782f362a7a340bb67e29fdbfd721fc87e3802dfb638826a8b0bff5d074574a9d", 2608⟩⟩

private def wrongUnitForecast : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/controls/wrong-unit-forecast.json"),
    ⟨"sha256:1b2d30bf83193ff4f251813528c8f3a2df80f01f1a2c5ae3e6a0bbe6b4db2cb5", 851⟩⟩

private def reversedRelease : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/controls/reversed-release.json"),
    ⟨"sha256:23469ba497b04cd9db84b64cab350684a5ef02230ab7bf1eb0a52060089efad8", 1097⟩⟩

private def fitGroupRelease : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/controls/fit-group-release.json"),
    ⟨"sha256:6efae6e5c818473f31f84c9fa0f616fd344ac4ac914b41d84d540e43fea4622b", 1097⟩⟩

private def lateMetadataRelease : Document :=
  ⟨raw (include_str "../../fixtures/registered_allowance/controls/late-metadata-release.json"),
    ⟨"sha256:fdcf3e1f67cdf48874b3c003bac1d50dd023374648398cb82b7dd76d369f98a2", 1097⟩⟩

private def refusal {α ε : Type} : Except ε α → Option ε
  | .error reason => some reason
  | .ok _ => none

private def selectAdoption (intake : Intake) (original : Document) : Intake :=
  { intake with adoption := original, approved := { intake.approved with original := original.measured } }

private def selectPlan (intake : Intake) (adoption plan : Document) : Intake :=
  let selected := selectAdoption intake adoption
  let header := { selected.approved.header with evaluation := plan.measured }
  { selected with evaluation := plan, approved := { selected.approved with header := header } }

private def intakeRefusal (input : Intake) : Option IntakeFailure := refusal (prepare input limits)

-- A larger allowance under a different criterion leaves the old decision fixed.
#guard intakeRefusal {originalRaw with adoption := revisedAdoption} == some (.adoption .originalMismatch)
#guard intakeRefusal (selectAdoption originalRaw standardDeviation) == some (.adoption .adoptionRejected)
#guard intakeRefusal (selectAdoption originalRaw negativeTolerance) == some (.adoption .negativeCriterion)

private def invalidAdoptionClock : Intake :=
  let selected := selectAdoption originalRaw lateAdoption
  let header := { selected.approved.header with adoptedAt := 15 }
  { selected with approved := { selected.approved with header := header } }

#guard intakeRefusal invalidAdoptionClock == some (.adoption .chronologyRejected)
#guard intakeRefusal {originalRaw with approved :=
  {originalApproval with scope := {originalScope with unit := footprint.measured}}} == some (.adoption .approvalMismatch)
#guard intakeRefusal {(selectAdoption originalRaw lateBasisAdoption) with basis := lateBasis} == some (.evidence .lateEvidence)
#guard intakeRefusal {(selectAdoption originalRaw wrongBasisAdoption) with basis := wrongBasis} == some (.evidence .wrongCriteria)
#guard intakeRefusal {originalRaw with evidence := [transfer, sensor, toleranceNote, thresholdNote]} ==
  some (.evidence .backingMismatch)
#guard intakeRefusal (selectAdoption revisedRaw foreignRisk) == some (.adoption .riskRejected)
#guard intakeRefusal (selectAdoption revisedRaw duplicateMarginals) == some (.adoption .riskRejected)
#guard intakeRefusal (selectPlan originalRaw latePlanAdoption latePlan) == some (.evaluation .latePlan)
#guard intakeRefusal (selectPlan originalRaw overlapPlanAdoption overlapPlan) == some (.evaluation .groupRejected)
#guard intakeRefusal (selectPlan originalRaw emptyPlanAdoption emptyPlan) == some (.evaluation .groupRejected)
#guard intakeRefusal (selectPlan originalRaw duplicatePlanAdoption duplicatePlan) == some (.evaluation .groupRejected)

private def initialRevisionRefusal : Option RevisionFailure := do
  let candidate ← (prepare revisedRaw limits).toOption
  refusal (beginLineage candidate)

private def revisionRefusal (input : Intake) : Option RevisionFailure := do
  let prior ← (prepare originalRaw limits).toOption
  let lineage ← (beginLineage prior).toOption
  let next ← (prepare input limits).toOption
  refusal (extendLineage lineage next)

private def incorrectPredecessor : Intake :=
  let selected := selectAdoption revisedRaw foreignPredecessor
  let header := { selected.approved.header with previous := some originalBasis.measured }
  { selected with approved := { selected.approved with header := header } }

#guard initialRevisionRefusal == some .unexpectedPredecessor
#guard revisionRefusal (selectPlan revisedRaw reusedRevisionAdoption reusedRevisionPlan) == some .exposedGroup
#guard revisionRefusal incorrectPredecessor == some .predecessorMismatch

private def permitRefusal (chosen : Selection) : Option OutcomeFailure := do
  let original ← (prepare originalRaw limits).toOption
  let lineage ← (beginLineage original).toOption
  refusal (admitOutcome lineage chosen)

#guard permitRefusal (selection originalApproval originalForecast rejectedRelease 12 14) == some .releasedTooEarly
#guard permitRefusal (selection originalApproval originalForecast originalForecast 12 16) == some .recordAlias
#guard permitRefusal { (selection originalApproval originalForecast rejectedRelease 12 16) with
  evaluation := revisedPlan.measured } == some .selectionMismatch

private def scoreRefusal (forecast release : Document) : Option OutcomeFailure := do
  let original ← (prepare originalRaw limits).toOption
  let lineage ← (beginLineage original).toOption
  let permit ← (admitOutcome lineage (selection originalApproval forecast release 12 16)).toOption
  refusal (score permit forecast release)

#guard scoreRefusal wrongUnitForecast rejectedRelease == some .forecastMismatch
#guard scoreRefusal originalForecast reversedRelease == some .releaseRejected
#guard scoreRefusal originalForecast fitGroupRelease == some .releaseMismatch
#guard scoreRefusal originalForecast lateMetadataRelease == some .releaseMismatch

private def staleReleaseRefusal : Option OutcomeFailure := do
  let prior ← (prepare originalRaw limits).toOption
  let before ← (beginLineage prior).toOption
  let revision ← (prepare revisedRaw limits).toOption
  let lineage ← (extendLineage before revision).toOption
  let permit ← (admitOutcome lineage (selection revisedApproval revisedForecast rejectedRelease 28 31)).toOption
  refusal (score permit revisedForecast rejectedRelease)

#guard staleReleaseRefusal == some .releaseMismatch

#print axioms RegisteredAllowanceCriteria.Criteria.rejected_sound
#print axioms RegisteredAllowanceCriteria.Criteria.within_sound
#print axioms RegisteredAllowanceCriteria.Criteria.joint_radius_coverage
#print axioms Prepared.same_adopted_scope
#print axioms Lineage.separate_evaluation
#print axioms Scored.decision_from_originals
#print axioms Scored.rejection_retained


private def originalFamily : Document := ⟨raw r#"{"adoption":{"bytes":1521,"sha256":"sha256:6b183058ed0a83ccb14c3faa730e890eb1914e10c7af25111bdf5a91a130f91b"},"evaluation":{"bytes":1066,"sha256":"sha256:53b5e11927a0e1320cde8ab8f62b8f0169b2fb7e619cd89681a57946ed97b079"},"families":[{"group":{"bytes":116,"sha256":"sha256:2532529baf3773174fceb1301762b1a03913179d425755e36dc53584b3ea0ef8"},"observation":{"bytes":1097,"sha256":"sha256:ace4b18e2b68dbc99df7ae8ae8fd328f5f1235442518152e9ecedbf67137d73b"},"siblings":[]}],"format":"geolean-registered-validation-acquisition-families/1","release":{"bytes":1097,"sha256":"sha256:ace4b18e2b68dbc99df7ae8ae8fd328f5f1235442518152e9ecedbf67137d73b"}}"#,
  ⟨"sha256:ad48c640ffa4ced32a8311db92773361c732c5b7c4a7c74376bc05d777541b75", 639⟩⟩

private def directWarrantReuse : Document := ⟨raw r#"{"adoption":{"bytes":1521,"sha256":"sha256:6b183058ed0a83ccb14c3faa730e890eb1914e10c7af25111bdf5a91a130f91b"},"evaluation":{"bytes":1066,"sha256":"sha256:53b5e11927a0e1320cde8ab8f62b8f0169b2fb7e619cd89681a57946ed97b079"},"families":[{"group":{"bytes":116,"sha256":"sha256:2532529baf3773174fceb1301762b1a03913179d425755e36dc53584b3ea0ef8"},"observation":{"bytes":125,"sha256":"sha256:4fb5a0d4fcbb59d58bdf27e11a5f063409c10de6e639c5c3bc0d9c1c90147f45"},"siblings":[]}],"format":"geolean-registered-validation-acquisition-families/1","release":{"bytes":1097,"sha256":"sha256:ace4b18e2b68dbc99df7ae8ae8fd328f5f1235442518152e9ecedbf67137d73b"}}"#,
  ⟨"sha256:8d4de2f2cf9dc7ffcec9f485d6e100d0e49ac97e39b312cbda22aeec0bee4727", 638⟩⟩

private def siblingWarrantReuse : Document := ⟨raw r#"{"adoption":{"bytes":1521,"sha256":"sha256:6b183058ed0a83ccb14c3faa730e890eb1914e10c7af25111bdf5a91a130f91b"},"evaluation":{"bytes":1066,"sha256":"sha256:53b5e11927a0e1320cde8ab8f62b8f0169b2fb7e619cd89681a57946ed97b079"},"families":[{"group":{"bytes":116,"sha256":"sha256:2532529baf3773174fceb1301762b1a03913179d425755e36dc53584b3ea0ef8"},"observation":{"bytes":1097,"sha256":"sha256:ace4b18e2b68dbc99df7ae8ae8fd328f5f1235442518152e9ecedbf67137d73b"},"siblings":[{"bytes":125,"sha256":"sha256:4fb5a0d4fcbb59d58bdf27e11a5f063409c10de6e639c5c3bc0d9c1c90147f45"}]}],"format":"geolean-registered-validation-acquisition-families/1","release":{"bytes":1097,"sha256":"sha256:ace4b18e2b68dbc99df7ae8ae8fd328f5f1235442518152e9ecedbf67137d73b"}}"#,
  ⟨"sha256:5ef4123edc03e74a027c51ea201cf1af21664f448c359bc3903e1c7c967f9327", 735⟩⟩

private def omittedFamily : Document := ⟨raw r#"{"adoption":{"bytes":1521,"sha256":"sha256:6b183058ed0a83ccb14c3faa730e890eb1914e10c7af25111bdf5a91a130f91b"},"evaluation":{"bytes":1066,"sha256":"sha256:53b5e11927a0e1320cde8ab8f62b8f0169b2fb7e619cd89681a57946ed97b079"},"families":[],"format":"geolean-registered-validation-acquisition-families/1","release":{"bytes":1097,"sha256":"sha256:ace4b18e2b68dbc99df7ae8ae8fd328f5f1235442518152e9ecedbf67137d73b"}}"#,
  ⟨"sha256:4247d660c462e3ffd9e6ca327e332cf45b56c3a90617d6fdc6ed7e059c9a6ae4", 407⟩⟩

private def foreignFamilyRelease : Document := ⟨raw r#"{"adoption":{"bytes":1521,"sha256":"sha256:6b183058ed0a83ccb14c3faa730e890eb1914e10c7af25111bdf5a91a130f91b"},"evaluation":{"bytes":1066,"sha256":"sha256:53b5e11927a0e1320cde8ab8f62b8f0169b2fb7e619cd89681a57946ed97b079"},"families":[{"group":{"bytes":116,"sha256":"sha256:2532529baf3773174fceb1301762b1a03913179d425755e36dc53584b3ea0ef8"},"observation":{"bytes":1097,"sha256":"sha256:ace4b18e2b68dbc99df7ae8ae8fd328f5f1235442518152e9ecedbf67137d73b"},"siblings":[]}],"format":"geolean-registered-validation-acquisition-families/1","release":{"bytes":1097,"sha256":"sha256:31b52a28bfa483637c7177d9a7f90aeef1b65c13db13cb5bdf10c1af9591c15e"}}"#,
  ⟨"sha256:555a7a723e10886506689635419d52ceda9a4bbf8806aecaa4e4ac7ae1db108e", 639⟩⟩

private def originalFamilyResult : Option (Decision × Option AdoptedValidationSource.Band) := do
  let chosen := selection originalApproval originalForecast rejectedRelease 12 16
  let prior ← (prepare originalRaw limits).toOption
  let lineage ← (beginLineage prior).toOption
  let permit ← (admitFamilyOutcome lineage chosen originalFamily.measured originalFamily).toOption
  let checked ← (scoreFamilyOutcome permit originalForecast rejectedRelease).toOption
  return (checked.decision, checked.excess)

private def familyRefusal (inventory : Document) (selectedOriginal : SourceIndex := inventory.measured) : Option FamilyFailure := do
  let chosen := selection originalApproval originalForecast rejectedRelease 12 16
  let prior ← (prepare originalRaw limits).toOption
  let lineage ← (beginLineage prior).toOption
  refusal (admitFamilyOutcome lineage chosen selectedOriginal inventory)

#guard originalFamilyResult == some (.rejected, some (2, 3))
#guard familyRefusal directWarrantReuse == some .retainedWarrant
#guard familyRefusal siblingWarrantReuse == some .retainedWarrant
#guard familyRefusal omittedFamily == some .groupMismatch
#guard familyRefusal foreignFamilyRelease == some .selectionMismatch
#guard familyRefusal siblingWarrantReuse originalFamily.measured == some .inventoryMismatch

#print axioms FamilyPermit.original_warrants_separate

end GeoLean.RegisteredAllowanceFixture

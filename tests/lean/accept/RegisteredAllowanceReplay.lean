import GeoLean.Validation.RegisteredAllowanceReplay

namespace GeoLean.RegisteredAllowanceFixture

open GeoLean.Wire (Limits)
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

#print axioms RegisteredAllowanceCriteria.Criteria.rejected_sound
#print axioms RegisteredAllowanceCriteria.Criteria.within_sound
#print axioms RegisteredAllowanceCriteria.Criteria.joint_radius_coverage
#print axioms Prepared.same_adopted_scope
#print axioms Lineage.separate_evaluation
#print axioms Scored.decision_from_originals
#print axioms Scored.rejection_retained

end GeoLean.RegisteredAllowanceFixture

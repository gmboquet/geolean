import GeoLean.OneStrata.R03.PriorReport

namespace GeoLean.OneStrataR03PriorFeasibleFixture

open GeoLean.OneStrata.R03
open GeoLean.OneStrata.R03.PriorFeasible
open PriorProjection (Row)

abbrev Fixture := List UInt8 × String

def fixture (text pin : String) : Fixture := (text.toUTF8.data.toList, pin)

def sectionRequest := fixture (include_str "../../fixtures/onestrata-r03-prior-feasible/section-request.json")
  "sha256:8a86d32b8b9fd91726ab461332e3a42457cc0b4b285e9b0acfcd5c1da2a76faf"
def originalSection := fixture (include_str "../../fixtures/onestrata-r03-prior-feasible/section.json")
  "sha256:890fd76ed789756f36fdfd7c38c95fc38ed181395e6d6ab5f2d7cac34ef4b370"
def service := fixture (include_str "../../fixtures/onestrata-r03-prior-contradiction/service.json")
  "sha256:7ae3213617de71516e6038fd730f60ec055cb742c8066a175ff87e9d5e7fee76"
def ablationRequest := fixture (include_str "../../fixtures/onestrata-r03-prior-feasible/ablation-request.json")
  "sha256:b2599c7ff77c86d03ceb1ffb1bfd0664c0ec1c859f7e1c5fb05099e84ec2ff20"
def prior := fixture (include_str "../../fixtures/onestrata-r03-prior-feasible/prior.json")
  "sha256:56e80a75c6a85338df657c8ec17a44b51dc461aa68f1083d3ad58fad9ee05a29"
def feasible := fixture (include_str "../../fixtures/onestrata-r03-prior-feasible/feasible.json")
  "sha256:5820d3a545cef6722802c4b31edfaf471b065b4a7ce464aa2ae1974ac6e8aaf0"
def changedRequest := fixture (include_str "../../fixtures/onestrata-r03-prior-feasible/changed-ablation-request.json")
  "sha256:99121c0adabfa3db1be35fbc122934ddffe5611ab1e3dccd88265e6cf6bc7e44"
def changedWeight := fixture (include_str "../../fixtures/onestrata-r03-prior-feasible/changed-weight.json")
  "sha256:359f919c5d58268e999e249caa8dfccae947d4ba39fb6b829b73cce2e6ac08b6"
def splitDepth := fixture (include_str "../../fixtures/onestrata-r03-prior-feasible/split-depth.json")
  "sha256:784ca90d51280edb552d6e0ebdeff6d8f7932fcb32d78aadab246bcc12a32336"
def changedDisplay := fixture
  (include_str "../../fixtures/onestrata-r03-published-positions/changed-adjusted-display.json")
  "sha256:a7ab8461661c93a9238068e39a663015bbb01527ba57c2fb7352eeda3c6a3b89"
def pooledSection := fixture (include_str "../../fixtures/onestrata-r03-pooled-blocks/section.json")
  "sha256:ed70b9d9f0928f350c383a60f0a1463f05c0db96231edee97e9d8d19e283d065"
def pooledSectionRequest := fixture (include_str "../../fixtures/onestrata-r03-pooled-blocks/section-request.json")
  "sha256:e79fda9f3718b0961b623b7e50bd5b698a41f8f3491d5e21b17777d39209330e"
def pooledAblationRequest := fixture (include_str "../../fixtures/onestrata-r03-pooled-blocks/ablation-request.json")
  "sha256:9228299c11fb3a60d35e68cfc4c4a9001ee3435f9f2cfa8cfea785f3cf7ccfd5"
def pooled := fixture (include_str "../../fixtures/onestrata-r03-pooled-blocks/pooled.json")
  "sha256:749b02867a7b06a329ab1069d2945278728a404f2702d5503683ee999eec4679"
def changedSummary := fixture (include_str "../../fixtures/onestrata-r03-pooled-blocks/changed-summary.json")
  "sha256:8eccc8e4a7863841b6f66d70590fce30861bd27492caa0d76e3dd00633b7ca74"
def splitCoincident := fixture (include_str "../../fixtures/onestrata-r03-pooled-blocks/split-coincident.json")
  "sha256:87761a47974ee2dbf7ab83bbce2b1f860f6c0159a7a078c6debf073a9030546c"
def staleDigest := fixture (include_str "../../fixtures/onestrata-r03-report-digest/stale-inner-digest.json")
  "sha256:d11c710ca7d1a358e171cfba1e41cd586a908e44e28f9a3fcc004360d039b056"
def removedMiss := fixture (include_str "../../fixtures/onestrata-r03-section-summary/removed-window-miss.json")
  "sha256:e807c25ad615e98f22f6b2e2fbd9cb6bff43ef1c360910d6ef5160a227dc7804"
def liftedCheckpoint := fixture (include_str "../../fixtures/onestrata-r03-section-summary/lifted-checkpoint-flag.json")
  "sha256:045cb38387f9d71080c9b6ed972ec68c178fbf04588a05fa1d034514863a1677"
def canonicalFixture := fixture (include_str "../../fixtures/onestrata-r03-report-digest/canonical-preimages.json")
  "sha256:15f897f5b5c29e4c608f6f9a04efed165d65f85a4e8f65ea8b3d2e79f291ff3a"

def digestPreimages : List Fixture :=
  match GeoLean.Wire.parseBytes canonicalFixture.1 ⟨131072, 2, 64, 8192⟩ with
  | .ok (.object rows) => rows.filterMap fun (pin, value) =>
      match value with | .string text => some (fixture text pin) | _ => none
  | _ => []

#guard digestPreimages.length == 16

/-- The synthetic hasher uses independently measured originals and canonical bodies. -/
def hashKnown (raw : List UInt8) : String :=
  let originals := [sectionRequest, originalSection, service, ablationRequest, prior, feasible,
    changedRequest, changedWeight, splitDepth, changedDisplay,
    pooledSection, pooledSectionRequest, pooledAblationRequest, pooled, changedSummary, splitCoincident,
    staleDigest, removedMiss, liftedCheckpoint]
  let matchesRaw := fun (item : Fixture) => item.1 == raw
  (((originals.find? matchesRaw).orElse fun _ => digestPreimages.find? matchesRaw).map Prod.snd).getD ""

def producer := GeoLean.Proof.OneStrataUseSource.bind hashKnown sectionRequest.2
  sectionRequest.1 originalSection.1 service.1 ⟨4194304, 32, 100000, 4096⟩

def originals (request report : Fixture) : PriorContradiction.Originals :=
  ⟨request.1, prior.1, report.1, request.2, report.2⟩

def replay (request report : Fixture) (variant : Variant) := do
  let selected ← producer
  let accepted ← check selected (originals request report) variant
  let middle ← accepted.rows[1]?
  return (accepted.groups.map (fun (group : DepthGroup) => group.members.map WeightedPoint.position),
    accepted.rows.map Row.fitted, middle.group.weight, middle.group.weightedTarget,
    middle.group.lower, middle.group.upper, middle.lowerMultiplier, accepted.published.loss)

#guard replay ablationRequest feasible .independentMonotone ==
  some ([[4], [2, 3], [1]], [401000, 641000, 901000], 5, 3205000, 1000, 1001000, 0, 12000000000)
#guard replay ablationRequest feasible .priorConstrained ==
  some ([[4], [2, 3], [1]], [401000, 650000, 901000], 5, 3205000, 650000, 750000, 45000, 12405000000)
#guard replay ablationRequest feasible .priorOnly ==
  some ([[4], [2, 3], [1]], [250500, 696000, 925500], 5, 3480000, 650000, 750000, 0, 120000000)

def competitor := do
  let selected ← producer
  let accepted ← check selected (originals ablationRequest feasible) .priorConstrained
  let ages := [401000, 660000, 901000]
  return (PriorProjection.squaredChange accepted.rows ages, PriorProjection.costChange accepted.rows ages)

#guard competitor == some (500000000, 1400000000)

def rowsBeforeOptimality (request report : Fixture) := do
  let selected ← producer
  let inputs ← PriorContradiction.bindInputs selected (originals request report)
  let domain := selected.producer.domain
  let variant := Variant.priorConstrained
  let groups ← groups? variant inputs.ablation domain inputs.windows selected.observed.positions
  let published ← GeoLean.Wire.Fields.decodeBytes
    (report? variant request.2 prior.2 sectionRequest.2 selected.target inputs.ablation.chart
      (PriorContradiction.calendarDomain inputs.ablation.chart domain)) report.1 PriorContradiction.ablationLimits
  projection? groups published

-- Re-pinning the changed request and report preserves the declared loss but
-- the existing dual certificate is no longer stationary for the new weight.
#guard (rowsBeforeOptimality changedRequest changedWeight).map
    (fun rows => rows[1]?.map fun row => (row.group.weight, row.gradientHalf,
      row.group.weight * row.fitted - row.group.weightedTarget)) == some (some (6, 45000, 94000))
#guard (replay changedRequest changedWeight .priorConstrained).isNone

-- Position 3 alone reports a different age at the same registered depth.
#guard (rowsBeforeOptimality ablationRequest splitDepth).isNone
#guard (replay ablationRequest splitDepth .priorConstrained).isNone

def unifiedFeasible (report : Fixture) := do
  let selected ← producer
  let accepted ← PriorReport.check selected (originals ablationRequest report)
  let .feasible constrained priorOnly := accepted.priors | none
  return (accepted.independent.rows.map Row.fitted, constrained.rows.map Row.fitted,
    priorOnly.rows.map Row.fitted)

#guard unifiedFeasible feasible == some ([401000, 641000, 901000], [401000, 650000, 901000],
  [250500, 696000, 925500])

def displaySummary (row : PublishedPositions.Display) :=
  (row.depth, row.weight, row.raw, row.adjusted,
    (row.producerInterval.lower, row.producerInterval.upper),
    row.adoptedWindow.map (fun band => (band.lower, band.upper)),
    (row.effectiveBounds.lower, row.effectiveBounds.upper))

def displayedCoincident := do
  let selected ← producer
  let accepted ← PriorReport.check selected (originals ablationRequest feasible)
  let first ← accepted.positions.published.lookup 2
  let second ← accepted.positions.published.lookup 3
  return (displaySummary first, displaySummary second)

#guard displayedCoincident == some
  ((599 / 400, 2, 701000, 701000, (681000, 721000), some (600000, 780000), (600000, 780000)),
   (599 / 400, 3, 601000, 601000, (581000, 621000), some (650000, 750000), (650000, 750000)))

-- All fitted ages and certificates are unchanged. The isolated arithmetic
-- checks still pass, but the whole report refuses a changed producer age.
#guard (replay ablationRequest changedDisplay .independentMonotone).isSome
#guard (replay ablationRequest changedDisplay .priorConstrained).isSome
#guard (replay ablationRequest changedDisplay .priorOnly).isSome
#guard (unifiedFeasible changedDisplay).isNone

def pooledProducer := GeoLean.Proof.OneStrataUseSource.bind hashKnown pooledSectionRequest.2
  pooledSectionRequest.1 pooledSection.1 service.1 ⟨4194304, 32, 100000, 4096⟩

def pooledReport (report : Fixture) := do
  let selected ← pooledProducer
  let checked ← PriorReport.check selected (originals pooledAblationRequest report)
  let blocks := checked.independent.published.blocks
  let first ← blocks.head?
  return (checked.independent.blocks.partition.map List.length,
    blocks.map PooledBlocks.Block.positions, first.age, first.weight,
    first.weightedTarget, first.lower, first.upper)

-- The first pool spans two depths, one of which contains two positions.
#guard pooledReport pooled == some ([2, 1], [[4, 2, 3], [1]], 652500, 6, 3915000, 1000, 1001000)

def pooledCertificateOnly (report : Fixture) := do
  let producer ← pooledProducer
  let inputs ← PriorContradiction.bindInputs producer (originals pooledAblationRequest report)
  let envelope ← inputs.readEnvelope
  let published ← (envelope.select (published? .independentMonotone)).map Subtype.val
  let groups ← groups? .independentMonotone inputs.ablation producer.producer.domain
    inputs.windows producer.observed.positions
  let rows ← projection? groups published
  return PriorProjection.accepts (groups.map DepthGroup.moments) rows

-- Both changes keep the same feasible optimum and alter only its block display.
#guard pooledCertificateOnly changedSummary == some true
#guard (pooledReport changedSummary).isNone
#guard pooledCertificateOnly splitCoincident == some true
#guard (pooledReport splitCoincident).isNone

-- The whole original report has its own measured pin. The same canonical
-- body and optimum are retained, with only the internal digest misstated.
#guard (replay ablationRequest staleDigest .independentMonotone).isSome
#guard (replay ablationRequest staleDigest .priorConstrained).isSome
#guard (replay ablationRequest staleDigest .priorOnly).isSome
#guard (unifiedFeasible staleDigest).isNone

def reportedSummary := do
  let selected ← pooledProducer
  let accepted ← PriorReport.check selected (originals pooledAblationRequest pooled)
  let summary := accepted.sectionSummary.published
  return (summary.positions, summary.rawReversals, summary.suppliedWindows, summary.windowMisses,
    summary.adjustedRange.lower, summary.adjustedRange.upper)

#guard reportedSummary == some (4, 1, 2, [4], 2 / 5, 9 / 10)

def digestAndFit (report : Fixture) := do
  let selected ← pooledProducer
  let .ok value := GeoLean.Wire.parseBytes report.1 PriorContradiction.ablationLimits | none
  let _ ← ReportDigest.check hashKnown value
  let _ ← check selected (originals pooledAblationRequest report) .independentMonotone
  return true

-- A fresh digest and valid optimum cannot stand in for the original summary.
#guard digestAndFit removedMiss == some true
#guard (pooledReport removedMiss).isNone
#guard digestAndFit liftedCheckpoint == some true
#guard (pooledReport liftedCheckpoint).isNone

def printedAgeEffect : Option ℚ := do
  let input := String.mk (List.replicate 61 '9') ++ "e12"
  let .number original ← GeoLean.Proof.OneStrataDecimal.decodeBytes input.toUTF8.data.toList ⟨64, 1, 1, 64⟩ | none
  let printed := "9." ++ String.mk (List.replicate 60 '9') ++ "E+72"
  let reconstructed ← GeoLean.Proof.OneStrataDecimal.decimalText? printed
  return original - reconstructed

#guard printedAgeEffect == some 0

#print axioms Checked.optimal
#print axioms Checked.pooled_blocks
#print axioms DepthGroup.loss_difference
#print axioms PriorReport.Checked.original_report
#print axioms PriorReport.Checked.original_positions
#print axioms PriorReport.Checked.internal_result_digest
#print axioms PriorReport.Checked.original_section_summary

end GeoLean.OneStrataR03PriorFeasibleFixture

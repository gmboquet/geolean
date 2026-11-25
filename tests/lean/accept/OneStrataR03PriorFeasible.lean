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
  "sha256:bec9f786936ec56db6150641862943ecf48e8be92eba849b34fdebb251b06643"
def changedRequest := fixture (include_str "../../fixtures/onestrata-r03-prior-feasible/changed-ablation-request.json")
  "sha256:99121c0adabfa3db1be35fbc122934ddffe5611ab1e3dccd88265e6cf6bc7e44"
def changedWeight := fixture (include_str "../../fixtures/onestrata-r03-prior-feasible/changed-weight.json")
  "sha256:00d293251141d2f7f6ba91e37221ad00ebd714a80c25c1a0e6c3c34431728b4d"
def splitDepth := fixture (include_str "../../fixtures/onestrata-r03-prior-feasible/split-depth.json")
  "sha256:31f29d9fc927e0652d72e314efa28461c424435d2623b13bd3b24caa5f71695c"
def changedDisplay := fixture
  (include_str "../../fixtures/onestrata-r03-published-positions/changed-adjusted-display.json")
  "sha256:c55a70b4b9ea62ee9e23dbcc01326a95f48b239b119f380cf46219c7151d1526"

/-- The synthetic hasher admits only the SHA-256-measured fixture bytes. -/
def hashKnown (raw : List UInt8) : String :=
  (([sectionRequest, originalSection, service, ablationRequest, prior, feasible,
    changedRequest, changedWeight, splitDepth, changedDisplay].find?
      fun item => item.1 == raw).map Prod.snd).getD ""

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

#print axioms Checked.optimal
#print axioms DepthGroup.loss_difference
#print axioms PriorReport.Checked.original_report
#print axioms PriorReport.Checked.original_positions

end GeoLean.OneStrataR03PriorFeasibleFixture

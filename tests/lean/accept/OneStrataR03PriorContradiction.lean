import GeoLean.OneStrata.R03.PriorContradiction

namespace GeoLean.OneStrataR03PriorContradictionFixture

open GeoLean.OneStrata.R03.PriorContradiction

abbrev Fixture := List UInt8 × String

def fixture (text pin : String) : Fixture := (text.toUTF8.data.toList, pin)

def sectionRequest := fixture (include_str "../../fixtures/onestrata-r03-prior-contradiction/section-request.json")
  "sha256:b68187957b830f6d1839f4e8f6782d13a68bc0dee41b91a209672300a64c6b6c"

def originalSection := fixture (include_str "../../fixtures/onestrata-r03-prior-contradiction/section.json")
  "sha256:8a667ae64822ed6ab315cb7b3aceec6c2ecf83382dba0dbad22d39f37304ad10"

def service := fixture (include_str "../../fixtures/onestrata-r03-prior-contradiction/service.json")
  "sha256:7ae3213617de71516e6038fd730f60ec055cb742c8066a175ff87e9d5e7fee76"

def ablationRequest := fixture (include_str "../../fixtures/onestrata-r03-prior-contradiction/ablation-request.json")
  "sha256:66877060a19fd9208edf118646a0c3e1188fe2a00aec8735f32fc99c20e7fdbc"

def prior := fixture (include_str "../../fixtures/onestrata-r03-prior-contradiction/prior.json")
  "sha256:29111c3d53f8a8cd9ddedf76e33c918b335674e2450d62b580cce24e31e51093"

def contradiction := fixture (include_str "../../fixtures/onestrata-r03-prior-contradiction/contradiction.json")
  "sha256:ba7a41d340fdb03ca2ec05433eebb747d357890b77a9c615d561132a4caa78b2"

def changedBound := fixture (include_str "../../fixtures/onestrata-r03-prior-contradiction/changed-bound.json")
  "sha256:1898ba672696454d13137c2970a53b7633d64e66d46f1a745a8669c9d0bc73d3"

def splitVariants := fixture (include_str "../../fixtures/onestrata-r03-prior-contradiction/split-variants.json")
  "sha256:0bc49f39f560c1f5a870c761a3760d23a6358e194a96ae192877591fb06d28b6"

/-- The replay measures SHA-256 outside Lean. The synthetic hash function
admits only these exact fixture byte strings and their measured digests. -/
def hashKnown (raw : List UInt8) : String :=
  (([sectionRequest, originalSection, service, ablationRequest, prior, contradiction,
    changedBound, splitVariants].find? fun item => item.1 == raw).map Prod.snd).getD ""

def producer := GeoLean.Proof.OneStrataUseSource.bind hashKnown sectionRequest.2
  sectionRequest.1 originalSection.1 service.1 ⟨4194304, 32, 100000, 4096⟩

def projection (point : Point) : Nat × ℚ × ℚ × ℚ :=
  (point.position, point.depth, point.band.lower, point.band.upper)

def replay (report : Fixture) := do
  let selected ← producer
  let checked ← check selected ⟨ablationRequest.1, prior.1, report.1, ablationRequest.2, report.2⟩
  return (projection checked.first, projection checked.second)

def decodedWitness (report : Fixture) := do
  let selected ← producer
  let ablation ← GeoLean.Wire.Fields.decodeBytes request? ablationRequest.1 ablationLimits
  GeoLean.Wire.Fields.decodeBytes
    (report? ablationRequest.2 prior.2 sectionRequest.2 selected.target ablation.chart
      (calendarDomain ablation.chart selected.producer.domain)) report.1 ablationLimits

#guard replay contradiction == some ((4, 197 / 400, 800000, 1001000), (2, 599 / 400, 1000, 500000))

-- Both variants claim a strict gap and the changed report has a new measured pin.
-- Its claimed lower bound differs from the original prior.
#guard (decodedWitness changedBound).map Witness.required == some 799999
#guard (replay changedBound).isNone

-- The reported prior-only variant chooses a different upper constraint.
#guard (decodedWitness splitVariants).isNone
#guard (replay splitVariants).isNone

#print axioms Checked.infeasible

end GeoLean.OneStrataR03PriorContradictionFixture

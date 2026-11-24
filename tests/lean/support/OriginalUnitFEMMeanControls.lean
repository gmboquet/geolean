import tests.lean.accept.OriginalUnitFEMMean

namespace GeoLean.OriginalUnitFEMMeanControlFixture

open GeoLean.Proof.Program GeoLean.Proof.Replay
open GeoLean.Scientific.Shared GeoLean.OriginalUnitFEMMeanFixture
open GeoLean.Wire GeoLean.Wire.Fields GeoLean.Wire.Graph

set_option maxRecDepth 50000
set_option maxHeartbeats 40000000

private def bytes (text : String) : List UInt8 := text.toUTF8.data.toList
private def limits : Limits := ⟨16384, 128, 2000000, 8192⟩
private def packet := bytes (include_str "../../fixtures/w48_unit_fem_mean/program.json")
private def request := bytes (include_str "../../fixtures/w48_unit_fem_mean/request.json")

private def cases : List String :=
  ["frame", "material", "boundary", "output_target", "parameter_law",
    "numerical_budget", "risk_budget", "assumptions", "source_selector", "root_index"]

private def variants :=
  (include_str "../../fixtures/w48_unit_fem_mean/changed-requests.jsonl").splitOn "\n"

private def requestResults := (cases.zip variants).map fun (role, text) =>
  let original := bytes text
  (role, requestAgreement original, acceptsRequest original)

private def expected : List (String × Option (Bool × Bool) × Bool) :=
  [("frame", some (false, true), false), ("material", some (false, true), false),
    ("boundary", some (false, true), false), ("output_target", some (false, true), false),
    ("parameter_law", some (false, true), false), ("numerical_budget", some (false, true), false),
    ("risk_budget", some (false, true), false), ("assumptions", some (true, false), false),
    ("source_selector", some (true, true), false), ("root_index", none, false)]

#guard variants.length = cases.length
#guard requestAgreement request = some (true, true)
#guard requestResults = expected
#eval requestResults

private def readsSelection (program request : List UInt8) : Bool := (do
  let selector ← decodeBytes (GeoLean.Proof.Source.request? 4096 32) request limits
  decodeBytes (view? 4096 32 256 selector) program limits).isSome

private def changedPacket := (32 : UInt8) :: packet
#guard readsSelection changedPacket request
#guard !acceptsProgram changedPacket request
#eval ("source_bytes", readsSelection changedPacket request, acceptsProgram changedPacket request)

private def newMethodPacket :=
  bytes (include_str "../../fixtures/w48_unit_fem_mean/unknown-method-program.json")
private def newMethodRequest :=
  bytes (include_str "../../fixtures/w48_unit_fem_mean/unknown-method-request.json")
private def newPacketDigest := "sha256:3ed2f1f7c5a9fd1d65cfa67ab6b207c4e992362fbd7ce713a02dafed4614feb0"
private def newRootDigest := "sha256:043defe762c9e0a6a60107c1d2b1ce444ad41be0f36d4d3546820de3b26da682"

private def unknownMethodRoot : Option GeoLean.Proof.Source.RawEntry := do
  let selector ← decodeBytes (GeoLean.Proof.Source.request? 4096 32) newMethodRequest limits
  let raw ← decodeBytes GeoLean.Proof.Source.raw? newMethodPacket limits
  if selector.source = newPacketDigest ∧ selector.reference = newRootDigest ∧
      raw.roots[selector.index]? = some newRootDigest then
    GeoLean.Proof.Source.findEntry raw newRootDigest "certificate"
  else
    none

private def measuredUnknownMethod : Option (List (List UInt8 × String)) := do
  let root ← unknownMethodRoot
  let rule ← field? (← object? ["conclusion", "premises", "rule"] root.payload) "rule"
  if (GeoLean.Proof.Source.rule? rule).isNone then
    some [(newMethodPacket, newPacketDigest),
      (Canonical.hashPreimage (Canonical.candidate root.envelope), newRootDigest)]
  else
    none

private def unknownMethodStatus : Bool × Bool :=
  match measuredUnknownMethod with
  | none => (false, true)
  | some measures => (true, acceptsProgram newMethodPacket newMethodRequest measures)

#guard unknownMethodStatus = (true, false)
#eval ("unsupported_method", unknownMethodStatus)

end GeoLean.OriginalUnitFEMMeanControlFixture

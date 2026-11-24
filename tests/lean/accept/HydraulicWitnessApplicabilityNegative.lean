import GeoLean.Foundation.HydraulicWitnessApplicability

namespace GeoLean.HydraulicWitnessApplicabilityNegativeFixture

open GeoLean.Foundation.HydraulicWitnessApplicability

private def raw (text : String) : List UInt8 := text.toUTF8.data.toList

private def selected : Selection where
  protocol := "sha256:eb9311d90839d66e6dac6560d2fc49e635064e1875de1dae3fa1c7d17e97105d"
  endpoint := "sha256:811ba463fefb1f36f7abce3771b7fdba7ad217cecb4af92926a72f2fbcdb909e"
  observation := "sha256:72326903bb138937a12b4b922685abd762a5e9fd118452735639c2db041a7fc1"
  witness := "sha256:eedd314dac6edceb55a2bfc7987a55877cb754e10d80a41af5c39639b4a9d948"
  producer := ⟨"synthetic-hydraulic-producer", "fixture:wet_dry",
    "sha256:5ea69c71f3bf48ac21e3aad86eeb3a2eb5df31610a1bfb4ef6c4a4b42a2f2dca",
    "sha256:68a1a437b4f791c1aa1e63ba27d50883ccad34aeddd9caa4e23a1584c34d8e39"⟩
  observer := "synthetic-independent-observer"
  implementation := "sha256:567a2925281147a05f227aff11ac7fb444a7d28147b62865ad63fcc9ef996713"
  workloadInput := "sha256:f75430b8a630c17c09885511e116ffa09831a61b9714f1954995b93c4c076805"
  workloadBytes := 184

private def originals : Originals := ⟨
  ⟨raw (include_str "../../../release/formal-handoffs/GL-W51-PIL01/fixtures/registered.json"),
    "sha256:eb9311d90839d66e6dac6560d2fc49e635064e1875de1dae3fa1c7d17e97105d"⟩,
  ⟨raw (include_str "../../../release/formal-handoffs/GL-W51-PIL01/fixtures/endpoint.json"),
    "sha256:811ba463fefb1f36f7abce3771b7fdba7ad217cecb4af92926a72f2fbcdb909e"⟩,
  ⟨raw (include_str "../../../release/formal-handoffs/GL-W51-PIL01/fixtures/observer-changed-forcing.json"),
    "sha256:72326903bb138937a12b4b922685abd762a5e9fd118452735639c2db041a7fc1"⟩,
  ⟨raw (include_str "../../../release/formal-handoffs/GL-W51-PIL01/fixtures/witness-v2.json"),
    "sha256:eedd314dac6edceb55a2bfc7987a55877cb754e10d80a41af5c39639b4a9d948"⟩⟩

private inductive Outcome where
  | applicable (frame datum : String) (readStart readFinish : Nat)
  | refused (failure : Failure)
  deriving DecidableEq

private def received : Outcome :=
  match check selected originals {bytes := 16384, depth := 16, nodes := 4096, stringChars := 512} with
  | .ok applied => .applicable applied.witness.val.scope.frame applied.witness.val.scope.verticalDatum
      applied.observation.val.readStarted applied.observation.val.readFinished
  | .error failure => .refused failure

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem rejects_observer_forcing_substitution :
    received = .refused .inputsMismatch := by
  decide +kernel

#print axioms rejects_observer_forcing_substitution

end GeoLean.HydraulicWitnessApplicabilityNegativeFixture

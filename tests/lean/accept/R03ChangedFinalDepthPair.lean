import GeoLean.Flooding.R03.ChangedInputSource

namespace GeoLean.Flooding.R03.ChangedInputFixture

open GeoLean.Wire
open GeoLean.Foundation.HydraulicWitnessApplicability (Original Originals Selection)
open GeoLean.Flooding.R03.ChangedInputSource

private def checkRun := GeoLean.Foundation.HydraulicWitnessApplicability.check

def raw (str : String) : List UInt8 := str.toUTF8.data.toList

def limits : Limits := {bytes := 16384, depth := 20, nodes := 4096, stringChars := 1024}

def baselineSelected : Selection where
  protocol := "sha256:eb9311d90839d66e6dac6560d2fc49e635064e1875de1dae3fa1c7d17e97105d"
  endpoint := "sha256:811ba463fefb1f36f7abce3771b7fdba7ad217cecb4af92926a72f2fbcdb909e"
  observation := "sha256:7e6e5f565f1545fe1e0f089f909d679de021310fd7ab1e2cd02c72abefa7af2e"
  witness := "sha256:eedd314dac6edceb55a2bfc7987a55877cb754e10d80a41af5c39639b4a9d948"
  producer := ⟨"synthetic-hydraulic-producer", "fixture:wet_dry",
    "sha256:5ea69c71f3bf48ac21e3aad86eeb3a2eb5df31610a1bfb4ef6c4a4b42a2f2dca",
    "sha256:68a1a437b4f791c1aa1e63ba27d50883ccad34aeddd9caa4e23a1584c34d8e39"⟩
  observer := "synthetic-independent-observer"
  implementation := "sha256:567a2925281147a05f227aff11ac7fb444a7d28147b62865ad63fcc9ef996713"
  workloadInput := "sha256:f75430b8a630c17c09885511e116ffa09831a61b9714f1954995b93c4c076805"
  workloadBytes := 184

def baselineOriginals : Originals where
  protocol := ⟨raw (include_str "../../../release/formal-handoffs/GL-W51-PIL01/fixtures/registered.json"),
    "sha256:eb9311d90839d66e6dac6560d2fc49e635064e1875de1dae3fa1c7d17e97105d"⟩
  endpoint := ⟨raw (include_str "../../../release/formal-handoffs/GL-W51-PIL01/fixtures/endpoint.json"),
    "sha256:811ba463fefb1f36f7abce3771b7fdba7ad217cecb4af92926a72f2fbcdb909e"⟩
  observation := ⟨raw (include_str "../../../release/formal-handoffs/GL-W51-PIL01/fixtures/observer.json"),
    "sha256:7e6e5f565f1545fe1e0f089f909d679de021310fd7ab1e2cd02c72abefa7af2e"⟩
  witness := ⟨raw (include_str "../../../release/formal-handoffs/GL-W51-PIL01/fixtures/witness-v2.json"),
    "sha256:eedd314dac6edceb55a2bfc7987a55877cb754e10d80a41af5c39639b4a9d948"⟩

def changedSelected : Selection where
  protocol := "sha256:d24d41c00e63b3c2219088290b0c9af2a61567a4c275247186af9f8182cae732"
  endpoint := "sha256:cffb06daa8074d071fdc2e7e82f8dd2fc5448cca766ab5ad754f0cf125debe14"
  observation := "sha256:cb42de01a51cb01df3524528b0739d7173641d30a6e49c4dcb2934bac643935d"
  witness := "sha256:e8be208c6008341387724ebfeb947f989ecc388245a0586f025a87c3bd541981"
  producer := ⟨"synthetic-hydraulic-producer", "fixture:wet_dry",
    "sha256:5ea69c71f3bf48ac21e3aad86eeb3a2eb5df31610a1bfb4ef6c4a4b42a2f2dca",
    "sha256:68a1a437b4f791c1aa1e63ba27d50883ccad34aeddd9caa4e23a1584c34d8e39"⟩
  observer := "synthetic-independent-observer"
  implementation := "sha256:567a2925281147a05f227aff11ac7fb444a7d28147b62865ad63fcc9ef996713"
  workloadInput := "sha256:09bd4e09640315b29767229bf10762fa64579115bcb0e2b1367e2a72ebd1786a"
  workloadBytes := 188

def changedOriginals : Originals where
  protocol := ⟨raw (include_str "../../../release/formal-handoffs/GL-PILOT-FLOODING-R03/fixtures/changed-run.json"),
    "sha256:d24d41c00e63b3c2219088290b0c9af2a61567a4c275247186af9f8182cae732"⟩
  endpoint := ⟨raw (include_str "../../../release/formal-handoffs/GL-PILOT-FLOODING-R03/fixtures/changed-endpoint.json"),
    "sha256:cffb06daa8074d071fdc2e7e82f8dd2fc5448cca766ab5ad754f0cf125debe14"⟩
  observation := ⟨raw (include_str "../../../release/formal-handoffs/GL-PILOT-FLOODING-R03/fixtures/changed-observer.json"),
    "sha256:cb42de01a51cb01df3524528b0739d7173641d30a6e49c4dcb2934bac643935d"⟩
  witness := ⟨raw (include_str "../../../release/formal-handoffs/GL-PILOT-FLOODING-R03/fixtures/changed-witness-v2.json"),
    "sha256:e8be208c6008341387724ebfeb947f989ecc388245a0586f025a87c3bd541981"⟩

def approved (planPin : String) : Approved :=
  ⟨planPin, "sha256:4312579c73450f2a3c8d101c518a0faded148e9d3bc77f0f024fed6f13c9b2b9",
    "sha256:3d53dbe3605cf5b99fdfb6702a87286b8f40062a3a712752b566d15abb1fb553", "synthetic-separated-control-reviewer", 100⟩

def documents (plan : Original) : Documents where
  plan := plan
  targetMap := ⟨raw (include_str "../../../release/formal-handoffs/GL-PILOT-FLOODING-R03/fixtures/target-map.json"),
    "sha256:4312579c73450f2a3c8d101c518a0faded148e9d3bc77f0f024fed6f13c9b2b9"⟩
  equations := ⟨raw (include_str "../../../release/formal-handoffs/GL-PILOT-FLOODING-R03/fixtures/fixture-equations.txt"),
    "sha256:3d53dbe3605cf5b99fdfb6702a87286b8f40062a3a712752b566d15abb1fb553"⟩

inductive Outcome where
  | compared (decision : Decision) (lower upper : ℚ)
  | unavailable
  deriving DecidableEq

def observe (plan : Original) : Outcome :=
  match checkRun baselineSelected baselineOriginals limits, checkRun changedSelected changedOriginals limits with
  | .ok before, .ok after =>
    match check (approved plan.measuredDigest) (documents plan) before after with
    | .ok checked => .compared checked.decision checked.directed.1 checked.directed.2
    | .error _ => .unavailable
  | _, _ => .unavailable

end GeoLean.Flooding.R03.ChangedInputFixture

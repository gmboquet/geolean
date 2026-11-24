import GeoLean.Proof.FloodingR03SurveyGraph

namespace GeoLean.Proof.FloodingR03SurveyGraphFixture

open GeoLean.Foundation
open GeoLean.Foundation.HydraulicWitnessApplicability (Original)
open GeoLean.Proof.FloodingR03SurveyGraph
open GeoLean.Validation.RegisteredAllowanceCriteria (Decision)

private def raw (text : String) : List UInt8 := text.toUTF8.data.toList

private def baseline : HydraulicWitnessApplicability.Selection where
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

private def baselineRaw : HydraulicWitnessApplicability.Originals := ⟨
  ⟨raw (include_str "../../../release/formal-handoffs/GL-W51-PIL01/fixtures/registered.json"),
    "sha256:eb9311d90839d66e6dac6560d2fc49e635064e1875de1dae3fa1c7d17e97105d"⟩,
  ⟨raw (include_str "../../../release/formal-handoffs/GL-W51-PIL01/fixtures/endpoint.json"),
    "sha256:811ba463fefb1f36f7abce3771b7fdba7ad217cecb4af92926a72f2fbcdb909e"⟩,
  ⟨raw (include_str "../../../release/formal-handoffs/GL-W51-PIL01/fixtures/observer.json"),
    "sha256:7e6e5f565f1545fe1e0f089f909d679de021310fd7ab1e2cd02c72abefa7af2e"⟩,
  ⟨raw (include_str "../../../release/formal-handoffs/GL-W51-PIL01/fixtures/witness-v2.json"),
    "sha256:eedd314dac6edceb55a2bfc7987a55877cb754e10d80a41af5c39639b4a9d948"⟩⟩

private def selected (graph : Original) : Selection where
  graph := graph.measuredDigest
  environment := "sha256:529afe192d23c780297a07d313e2a1d514efed9cd3523050893fae43d8de8929"
  endpointClaim := "sha256:90f5d80c974a7adeee8c7ebd7624f7c764d65098a4fa033e35dd6d5f0b82a01d"
  endpointReport := "sha256:448a6df63f07ad1308bd8f0618022302949f0146a4cde62ba997bb3736b8cc95"
  endpointInventory := "sha256:95b3a7ceacab888dc10f8bb95070719bb861002bff0b8b681b25b73658f39d5e"
  surveyRequest := "sha256:a64302a5f195d63b52d5daa825527af0d22860820dba6e2a67b4c009e14b37ef"
  surveyClaim := "sha256:a463cc3706418814ff1599222a76d1456b86058334160855a48bce543acc1d84"
  surveyReport := "sha256:20be352ecbb85e23586b31bcbe49a5ebd1189689ae5932ff61872470d4bce448"
  survey := "sha256:b81cd924349a844b8bb082478f7ed669e57b4de4386e3ec3431f681b64e9c214"
  cell := "channel"

private def documents (graph : Original) : Documents where
  graph := graph
  endpointClaim := ⟨raw (include_str "../../../release/formal-handoffs/GL-W48-PIL01/fixtures/endpoint-claim.json"),
    "sha256:90f5d80c974a7adeee8c7ebd7624f7c764d65098a4fa033e35dd6d5f0b82a01d"⟩
  surveyRequest := ⟨raw (include_str "../../../release/formal-handoffs/GL-W48-PIL01/fixtures/survey-request.json"),
    "sha256:a64302a5f195d63b52d5daa825527af0d22860820dba6e2a67b4c009e14b37ef"⟩
  surveyClaim := ⟨raw (include_str "../../../release/formal-handoffs/GL-W48-PIL01/fixtures/survey-claim.json"),
    "sha256:a463cc3706418814ff1599222a76d1456b86058334160855a48bce543acc1d84"⟩
  survey := ⟨raw (include_str "../../../release/formal-handoffs/GL-W48-PIL01/fixtures/survey.json"),
    "sha256:b81cd924349a844b8bb082478f7ed669e57b4de4386e3ec3431f681b64e9c214"⟩

inductive Outcome where
  | comparison (decision : Decision) (lower : ℚ) (upper : Option ℚ)
  | rejected (reason : Failure)
  | runUnavailable
  deriving DecidableEq

def observe (graph : Original) : Outcome :=
  match HydraulicWitnessApplicability.check baseline baselineRaw
    {bytes := 16384, depth := 24, nodes := 4096, stringChars := 1024} with
  | .ok run =>
    match check (selected graph) (documents graph) run with
    | .ok verified => .comparison verified.decision verified.discrepancy.lower verified.discrepancy.upper
    | .error reason => .rejected reason
  | .error _ => .runUnavailable

end GeoLean.Proof.FloodingR03SurveyGraphFixture

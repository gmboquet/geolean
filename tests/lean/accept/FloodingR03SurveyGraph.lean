import GeoLean.Proof.FloodingR03SurveyGraphFixture

namespace GeoLean.FloodingR03SurveyGraphProofFixture

open GeoLean.Proof.FloodingR03SurveyGraphFixture

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem exact_edge_composes_depth_comparison :
    observe ⟨(include_str "../../../release/formal-handoffs/GL-W48-PIL01/fixtures/graph.json").toUTF8.data.toList, "sha256:1eda73feb1652bfb1a36fdffe1f0843a09fd41a4a563c99da6577122f8689a2a"⟩ =
      .comparison .within (1/4) (some (1/4)) := by
  decide +kernel

#print axioms exact_edge_composes_depth_comparison

end GeoLean.FloodingR03SurveyGraphProofFixture

import GeoLean.Proof.FloodingR03SurveyGraphFixture

namespace GeoLean.FloodingR03SurveyGraphNegativeProofFixture

open GeoLean.Proof.FloodingR03SurveyGraphFixture

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem surrogate_predecessor_is_refused :
    observe ⟨(include_str "../../../release/formal-handoffs/GL-W48-PIL01/fixtures/graph-foreign-edge.json").toUTF8.data.toList, "sha256:0d44d27a9fc9000bfe431f54c08a16f11c0558284a6c6cf8769af41f75d8dfbe"⟩ =
      .rejected .graphMismatch := by
  decide +kernel

#print axioms surrogate_predecessor_is_refused

end GeoLean.FloodingR03SurveyGraphNegativeProofFixture

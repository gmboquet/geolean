import GeoLean.Statistics.MeanReportSource

namespace GeoLean.OriginalMeanReportFixture
open GeoLean.Statistics GeoLean.Statistics.MeanReportSource GeoLean.Wire

private def reportText (center : String) : String := r#"{
  "format":"scicert-mean-report-claim/0.1",
  "procedure":{
    "format":"scicert-uniform-box-mean-claim/0.1",
    "law":{"kind":"continuous-uniform-box/v1"},
    "base":{
      "format":"scicert-affine-mean-claim/0.1",
      "family":{
        "format":"scicert-affine-family-claim/0.1",
        "model":{
          "operator":{"kind":"csr/v1","n":1,"rows":[0,1],"columns":[0],"values":["1/1"]},
          "rhs_coefficients":[["1/1"]],
          "parameter_box":[{"lower":"0/1","upper":"1/1"}],
          "qoi":{"offset":"0/1","weights":["1/1"]},
          "output_dimension":[0,0,0,0,0,0,0]
        },
        "candidate_coefficients":[["1/1"]],
        "coordinate_radius":"0/1"
      },
      "statistics":{
        "format":"scicert-bounded-iid-claim/0.1",
        "target":"common-expectation/v1",
        "count":2,
        "support":{"lower":"0/1","upper":"1/1"},
        "numerical_error":"0/1",
        "sampling_radius":"2/1",
        "total_radius":"2/1",
        "risk":"1/20"
      }
    }
  },
  "inputs":[["1/4"],["3/4"]],
  "values":["1/4","3/4"],
  "execution_error":"0/1",
  "center":""# ++ center ++ r#"",
  "radius":"2/1"
}"#

private def bytes (center : String) := (reportText center).toUTF8.data.toList
private def limits : Limits := {bytes := 4096, depth := 24, nodes := 256}
private def replay (center : String) := replayObservedArithmetic 96 (bytes center) limits

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem original_ordered_observations_and_center :
    (replay "1/2").map (fun audited =>
      (audited.val.inputs, audited.val.values, audited.val.center, audited.val.radius)) =
        some ([[1/4], [3/4]], [1/4, 3/4], 1/2, 2) := by
  decide +kernel

theorem original_bytes_supply_observed_mean_rule :
    ∃ audited, replay "1/2" = some audited ∧ MeanReport.ObservedRule audited.val := by
  have present : (replay "1/2").isSome = true := by decide +kernel
  cases selected : replay "1/2" with
  | none => simp [selected] at present
  | some audited => exact ⟨audited, rfl, (replayObservedArithmetic_sound selected).2.1⟩

#print axioms original_ordered_observations_and_center
#print axioms original_bytes_supply_observed_mean_rule

end GeoLean.OriginalMeanReportFixture

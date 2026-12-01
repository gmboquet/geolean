import GeoLean.Proof.RefinedCoupledStudyCoverage

namespace GeoLean.RefinedCoupledCoverageFixture

open GeoLean.Wire GeoLean.Dynamics
open GeoLean.Proof.RefinedCoupledStudyCoverage
open GeoLean.Statistics.SharedHistoryCoverage GeoLean.Statistics.SharedStudyCoverage
open ForcedSharedAgeSupport.InversePublication (PosteriorProjection)

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

private def band (lower upper : String) : Value := .object [("lower", .string lower), ("upper", .string upper)]
private def point (value : String) : Value := band value value
private def histories : Value := .array [.string "gradual", .string "pulsed"]
private def selected : Selection := ⟨"parent-publication", "parent-report", "same-fem", "terminal-proof", "new-model"⟩
private def anchors : Anchors :=
  ⟨"execution", "alignment", "packet", "registration", "parent-sampler", "affine", "fit", "proposal", 1, true, 1, 1/2500⟩
private def reference : E2EForwardPublication.Projection :=
  ⟨1/2, 3/4, (1/2,3/4), (1/5000,3/10000),
    [("gradual", (3/4,3/4), (2/3,2/3)), ("pulsed", (1/4,1/4), (1/3,1/3))]⟩
private def posterior : PosteriorProjection :=
  ⟨"BOUNDED", (1/3,2/3), some [("gradual", (1/2,1/2)), ("pulsed", (1/2,1/2))]⟩

private def weights (first := "1/2") (second := "1/2") : Value :=
  .object [("gradual", point first), ("pulsed", point second)]
private def lowerCell := band "0/1" "1/2"
private def upperCell := band "1/2" "1/1"
private def narrower := band "1/2" "3/4"
private def identifies : Value := .object [("fitted_shared_age_posterior", .object [
  ("format", .string "scicert-e2e-shared-age-fitted-posterior/1"),
  ("target_projection", .string "fitted-posterior-sampler/v1"), ("status", .string "BOUNDED"),
  ("continuum_fem_packet_sha256", .string "packet"), ("alignment_sha256", .string "alignment"),
  ("confirmation_used_in_posterior", .bool false), ("continuum_dyadic_depth", .integer 1),
  ("normalizer", band "1/3" "2/3"), ("history_probabilities", weights),
  ("cells", .array ([lowerCell, upperCell].map fun b =>
    .object [("continuum_qoi_enclosure", b), ("history_probabilities", weights)]))])]

private def terminals : Value := .object [
  ("gradual", .object [("reservoir_slow", point "3/4"), ("reservoir_fast", point "2/3")]),
  ("pulsed", .object [("reservoir_slow", point "1/4"), ("reservoir_fast", point "1/3")])]

private def expectations : Value := .object [
  ("diffusion_qoi", point "1/2"), ("reservoir_slow", point "1/2"),
  ("reservoir_fast", point "1/2"), ("history_posterior_probability", point "1/2")]

private def clipped (index : Int) (original overlap : Value) (posteriorWeights := weights) : Value := .object [
  ("original_cell_index", .integer index), ("original_continuum_qoi_enclosure", original),
  ("continuum_qoi_enclosure", overlap), ("posterior_history_weights", posteriorWeights),
  ("terminal_enclosures", terminals), ("target_expectation_enclosures", expectations)]

private def boundary := clipped 0 lowerCell (point "1/2")
private def interior := clipped 1 upperCell narrower

private def coveragePacket : Value := .object [
  ("format", .string "scicert-bounded-iid/0.1"), ("witness", .object [("degree", .integer 10)]),
  ("claim", .object [("format", .string "scicert-bounded-iid-claim/0.1"), ("count", .integer 256),
    ("support", band "0/1" "1/1"), ("numerical_error", .string "1/20000"), ("sampling_radius", .string "999/10000"),
    ("total_radius", .string "1999/20000"), ("risk", .string "1/80"), ("target", .string "common-expectation/v1")])]

private def procedure (cells : List Value) : Value :=
  .object [("format", .string "scicert-e2e-controlled-statistical-procedure/0.5"),
    ("protocol_sha256", .string "execution"), ("bounded_iid", .object [("diffusion_qoi", coveragePacket)]),
    ("law", .object [
      ("diffusion_projection", .object [("exact_mean_at_all_times", .string "1/2")]),
      ("posterior_projection", .object [
        ("format", .string "scicert-e2e-fitted-posterior-sampling-projection/1"),
        ("source_fit", .string "fitted-posterior-sampler/v1"), ("fit_sha256", .string "fit"),
        ("reservoir_model_sha256", .string "affine"), ("history_order", histories), ("terminal_time", .string "3/4"),
        ("posterior_probability_enclosures", weights), ("terminal_enclosures", terminals),
        ("target_expectation_enclosures", expectations),
        ("sampler", .object [("first_history_bucket_count", .string "9223372036854775808")]),
        ("per_draw_reservoir_error_limit", .string "1/20000"),
        ("absolute_expectation_transport_limit", .string "1/20000"),
        ("absolute_expectation_transport_upper", .string "0/1"),
        ("registered_reservoir_forcing", .object [
          ("kind", .string "shift-registered-forcing-by-candidate-offset/v1"),
          ("component", .string "slow"), ("scale", .string "1/1"), ("effective_gain", .string "1/2500"),
          ("registration_sha256", .string "registration"), ("fem_packet_sha256", .string "packet"),
          ("sampling_model_sha256", .string "new-model"), ("continuum_qoi_enclosure", narrower),
          ("shared_derivative_shift_enclosure", band "1/5000" "3/10000"),
          ("refinement", .object [("coupled_publication_sha256", .string "parent-publication"),
            ("coupled_report_sha256", .string "parent-report"), ("fem_refinement_sha256", .string "same-fem"),
            ("terminal_refinement_sha256", .string "terminal-proof")])])]),
      ("shared_age_target_projection", .object [
        ("format", .string targetFormat), ("status", .string "WITHIN_FROZEN_TRANSPORT"),
        ("posterior_sha256", .string "fit"), ("proposal_sha256", .string "proposal"),
        ("continuum_fem_packet_sha256", .string "packet"), ("history_order", histories),
        ("original_continuum_qoi_enclosure", band "0/1" "1/1"), ("refined_continuum_qoi_enclosure", narrower),
        ("original_continuum_dyadic_depth", .integer 1), ("cells", .array cells),
        ("target_expectation_enclosures", expectations), ("frozen_transport_limit", .string "1/20000"),
        ("posterior_to_proposal_transport_upper", .string "0/1")])])]

private def checked (document : Value) (source := selected) : Option Unit := do
  let fit ← decodeFittedDesign document
  GeoLean.Proof.RefinedCoupledStudyCoverage.checkDesign source anchors fit (0, 1) [(0,1/2),(1/2,1)]
    reference posterior document identifies

private def selectedProcedure := procedure [boundary, interior]

private def rejectChange (path : List String) (replacement : String) : Bool :=
  match replaceConfirmationPolicyText selectedProcedure path replacement with
  | none => false
  | some changed => (checked changed).isNone

-- Executable controls of the outcome-free checker, separate from the generic soundness audit.
#eval do
  unless (checked selectedProcedure).isSome do
    throw (IO.userError "Refused the exact refined design")
  let controls := [
    ("omitted closed-cell boundary", (checked (procedure [interior])).isNone),
    ("rewritten cell weights", (checked (procedure [boundary, clipped 1 upperCell narrower (weights "1/3" "2/3")])).isNone),
    ("foreign FEM refinement", (checked selectedProcedure { selected with femRefinement := "foreign" }).isNone),
    ("attenuated gain", rejectChange ["law", "posterior_projection", "registered_reservoir_forcing", "effective_gain"] "1/25000"),
    ("relaxed risk", rejectChange ["bounded_iid", "diffusion_qoi", "claim", "risk"] "1/40")]
  for (name, refused) in controls do
    unless refused do throw (IO.userError s!"Accepted {name}")
    IO.println s!"Refused {name}"
  IO.println "Accepted the exact refined design"

end GeoLean.RefinedCoupledCoverageFixture

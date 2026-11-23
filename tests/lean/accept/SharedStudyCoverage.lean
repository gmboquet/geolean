import GeoLean.Statistics.SharedStudyCoverage
import GeoLean.Wire.CanonicalEncoding

namespace GeoLean.SharedStudyCoverageFixture

open GeoLean.Wire GeoLean.Wire.Fields
open GeoLean.Statistics.SharedHistoryCoverage GeoLean.Statistics.SharedStudyCoverage
open GeoLean.Dynamics E2EForwardPublication
open ForcedSharedAgeSupport.InversePublication (PosteriorProjection)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private def anchors : Anchors :=
  ⟨"execution", "alignment", "fem", "forcing", "sampling-model", "reservoirs", "fit", "proposal", 2, true, 1/4, 1/8⟩

private def point (value : ℚ) : Band := ⟨value, value⟩

private def design : FittedDesign := ⟨"gradual", "pulsed",
  ⟨⟨256, 0, 1, 0, 1/10, 1/10, 1/80, 10⟩, grid / 2, point (1/2), 0, 1/10,
    ![point (1/2), point (3/4), point (2/3), point 1], ![point (1/2), point (1/4), point (1/3), point 0]⟩⟩

private def forward : Projection :=
  ⟨1/2, 3/4, (0, 1/2), (0, 1/16), [("gradual", (3/4, 3/4), (2/3, 2/3)), ("pulsed", (1/4, 1/4), (1/3, 1/3))]⟩

private def posterior : PosteriorProjection :=
  ⟨"BOUNDED", (1/3, 2/3), some [("gradual", (1/2, 1/2)), ("pulsed", (1/2, 1/2))]⟩

private def histories : Value := .array [.string "gradual", .string "pulsed"]

private def identification (confirmationUsed : Bool) (pulsedUpper : String) : Value :=
  .object [("fitted_shared_age_posterior", .object [
    ("format", .string "scicert-e2e-shared-age-fitted-posterior/1"),
    ("target_projection", .string "fitted-posterior-sampler/v1"), ("status", .string "BOUNDED"),
    ("continuum_fem_packet_sha256", .string "fem"), ("alignment_sha256", .string "alignment"),
    ("continuum_dyadic_depth", .integer 2), ("confirmation_used_in_posterior", .bool confirmationUsed),
    ("normalizer", .object [("lower", .string "1/3"), ("upper", .string "2/3")]),
    ("history_probabilities", .object [
      ("gradual", .object [("lower", .string "1/2"), ("upper", .string "1/2")]),
      ("pulsed", .object [("lower", .string "1/2"), ("upper", .string pulsedUpper)])])])]

private def procedure (fit := "fit") (packet := "fem") (state := "WITHIN_FROZEN_TRANSPORT")
    (component := "slow") : Value := .object [
  ("format", .string "scicert-e2e-controlled-statistical-procedure/0.5"), ("protocol_sha256", .string "execution"),
  ("law", .object [
    ("posterior_projection", .object [
      ("source_fit", .string "fitted-posterior-sampler/v1"), ("fit_sha256", .string fit),
      ("reservoir_model_sha256", .string "reservoirs"), ("history_order", histories), ("terminal_time", .string "3/4"),
      ("registered_reservoir_forcing", .object [
        ("kind", .string "scaled-centered-fem-forcing-to-reservoir/v1"), ("fem_packet_sha256", .string packet),
        ("registration_sha256", .string "forcing"), ("sampling_model_sha256", .string "sampling-model"),
        ("component", .string component), ("scale", .string "1/4"), ("effective_gain", .string "1/8"),
        ("continuum_qoi_enclosure", .object [("lower", .string "0/1"), ("upper", .string "1/2")]),
        ("shared_derivative_shift_enclosure", .object [("lower", .string "0/1"), ("upper", .string "1/16")])])]),
    ("shared_age_target_projection", .object [
      ("format", .string "scicert-e2e-shared-age-target-projection/1"), ("status", .string state),
      ("posterior_sha256", .string "fit"), ("proposal_sha256", .string "proposal"),
      ("continuum_fem_packet_sha256", .string "fem"), ("history_order", histories), ("continuum_dyadic_depth", .integer 2),
      ("frozen_transport_limit", .string "0/1"), ("posterior_to_proposal_transport_upper", .string "0/1"),
      ("best_grid_transport_upper", .string "0/1")])])]

private def fromJSON (doc : Value) : Option Value := do
  let raw ← (Canonical.canonicalEncode doc).toOption
  decodeBytes some raw {}

private def checked (forward : Projection) (posterior : PosteriorProjection) (p i : Value) : Option Unit := do
  bindDesign anchors design forward posterior (← fromJSON p) (← fromJSON i)

theorem direct_sampler_agrees : checked forward posterior (procedure) (identification false "1/2") = some () :=
  by decide +kernel

theorem midpoint_ties_to_even : nearestEven (5/2) = 2 ∧ nearestEven (7/2) = 4 := by decide +kernel

theorem different_cut_refused : ¬ Matches {design with design.cut := grid / 2 + 1} forward posterior :=
  by decide +kernel

theorem stale_fit_refused : (checked forward posterior (procedure (fit := "stale")) (identification false "1/2")).isNone :=
  by decide +kernel

theorem foreign_packet_refused :
    (checked forward posterior (procedure (packet := "foreign")) (identification false "1/2")).isNone := by decide +kernel

theorem different_component_refused :
    (checked forward posterior (procedure (component := "fast")) (identification false "1/2")).isNone := by decide +kernel

theorem confirmation_leak_refused : (checked forward posterior (procedure) (identification true "1/2")).isNone :=
  by decide +kernel

theorem foreign_posterior_refused : (checked forward posterior (procedure) (identification false "3/4")).isNone :=
  by decide +kernel

theorem zero_normalizer_refused : (checked forward {posterior with normalizer := (0, 2/3)}
    (procedure) (identification false "1/2")).isNone := by decide +kernel

theorem reversed_terminal_order_refused : (checked {forward with terminals := forward.terminals.reverse}
    posterior (procedure) (identification false "1/2")).isNone := by decide +kernel

theorem excessive_transport_refused : (checked forward posterior (procedure (state := "TRANSPORT_EXCEEDS_FROZEN_LIMIT"))
    (identification false "1/2")).isNone := by decide +kernel

#print axioms direct_sampler_agrees
#print axioms midpoint_ties_to_even
#print axioms different_cut_refused
#print axioms stale_fit_refused
#print axioms foreign_packet_refused
#print axioms different_component_refused
#print axioms confirmation_leak_refused
#print axioms foreign_posterior_refused
#print axioms zero_normalizer_refused
#print axioms reversed_terminal_order_refused
#print axioms excessive_transport_refused

end GeoLean.SharedStudyCoverageFixture

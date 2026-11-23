import GeoLean.Proof.ControlledStudyCoverage
import GeoLean.Statistics.CoupledForwardCoverage
import GeoLean.Wire.CanonicalEncoding

namespace GeoLean.SharedStudyCoverageFixture

open GeoLean.Wire GeoLean.Wire.Fields
open GeoLean.Statistics.SharedHistoryCoverage GeoLean.Statistics.SharedStudyCoverage
open GeoLean.Dynamics E2EForwardPublication
open ForcedSharedAgeSupport.InversePublication (PosteriorProjection)
open GeoLean.Proof.ControlledStudyCoverage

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

private def pointWire (value : String) : Value :=
  .object [("lower", .string value), ("upper", .string value)]

private def historyTerminals (slow fast : String) : Value :=
  .object [("reservoir_slow", pointWire slow), ("reservoir_fast", pointWire fast)]

private def coveragePacket : Value := .object [
  ("format", .string "scicert-bounded-iid/0.1"), ("witness", .object [("degree", .integer 10)]),
  ("claim", .object [("format", .string "scicert-bounded-iid-claim/0.1"), ("count", .integer 256),
    ("support", .object [("lower", .string "0/1"), ("upper", .string "1/1")]),
    ("numerical_error", .string "0/1"), ("sampling_radius", .string "1/10"), ("total_radius", .string "1/10"),
    ("risk", .string "1/80"), ("target", .string "common-expectation/v1")])]

private def procedure (fit := "fit") (packet := "fem") (state := "WITHIN_FROZEN_TRANSPORT")
    (component := "slow") (kind := "scaled-centered-fem-forcing-to-reservoir/v1") (scale := "1/4")
    (gain := "1/8") (time := "3/4") (fittedSlow : Option String := none) : Value :=
  let projected : List (String × Value) := match fittedSlow with
    | none => []
    | some gradualSlow => [
        ("posterior_probability_enclosures", .object [("gradual", pointWire "1/2"), ("pulsed", pointWire "1/2")]),
        ("sampler", .object [("first_history_bucket_count", .string "9223372036854775808")]),
        ("absolute_expectation_transport_limit", .string "0/1"), ("absolute_expectation_transport_upper", .string "0/1"),
        ("per_draw_reservoir_error_limit", .string "0/1"),
        ("terminal_enclosures", .object [
          ("gradual", historyTerminals gradualSlow "2/3"), ("pulsed", historyTerminals "1/4" "1/3")])]
  let diffusion := [("diffusion_projection", Value.object [("exact_mean_at_all_times", .string "1/2")])]
  let bounded := [("bounded_iid", Value.object [("diffusion_qoi", coveragePacket)])]
  .object ([
  ("format", .string "scicert-e2e-controlled-statistical-procedure/0.5"), ("protocol_sha256", .string "execution"),
  ("law", .object ([
    ("posterior_projection", .object ([
      ("source_fit", .string "fitted-posterior-sampler/v1"), ("fit_sha256", .string fit),
      ("reservoir_model_sha256", .string "reservoirs"), ("history_order", histories), ("terminal_time", .string time),
      ("registered_reservoir_forcing", .object [
        ("kind", .string kind), ("fem_packet_sha256", .string packet),
        ("registration_sha256", .string "forcing"), ("sampling_model_sha256", .string "sampling-model"),
        ("component", .string component), ("scale", .string scale), ("effective_gain", .string gain),
        ("continuum_qoi_enclosure", .object [("lower", .string "0/1"), ("upper", .string "1/2")]),
        ("shared_derivative_shift_enclosure", .object [("lower", .string "0/1"), ("upper", .string "1/16")])])]
      ++ projected)),
    ("shared_age_target_projection", .object [
      ("format", .string "scicert-e2e-shared-age-target-projection/1"), ("status", .string state),
      ("posterior_sha256", .string "fit"), ("proposal_sha256", .string "proposal"),
      ("continuum_fem_packet_sha256", .string "fem"), ("history_order", histories), ("continuum_dyadic_depth", .integer 2),
      ("frozen_transport_limit", .string "0/1"), ("posterior_to_proposal_transport_upper", .string "0/1"),
      ("best_grid_transport_upper", .string "0/1")])]
    ++ (if fittedSlow.isSome then diffusion else [])))]
    ++ (if fittedSlow.isSome then bounded else []))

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

private def coupledForward : Projection :=
  { forward with terminals := [("gradual", (5/8, 5/8), (2/3, 2/3)), ("pulsed", (1/4, 1/4), (1/3, 1/3))] }

private def coupledKind := "shift-registered-forcing-by-candidate-offset/v1"

private def coupledProcedure (kind := coupledKind) (scale := "1/1") (gain := "1/2")
    (time := "3/4") (gradualSlow := "5/8") : Value :=
  procedure (kind := kind) (scale := scale) (gain := gain) (time := time) (fittedSlow := some gradualSlow)

private def checkedCoupled (p : Value) : Option Unit := do
  let original ← fromJSON p
  let fitted ← decodeFittedDesign original
  GeoLean.Statistics.CoupledForwardCoverage.checkDesign { anchors with scale := 1, effectiveGain := 1/2 }
    fitted coupledForward posterior original (← fromJSON (identification false "1/2"))

#eval do
  unless (checkedCoupled coupledProcedure).isSome do
    throw (IO.userError "Refused the exact coupled terminal rows")
  let controls := [
    ("legacy forcing tag", coupledProcedure (kind := "scaled-centered-fem-forcing-to-reservoir/v1")),
    ("attenuated scale", coupledProcedure (scale := "1/4")),
    ("attenuated gain", coupledProcedure (gain := "1/8")),
    ("changed horizon", coupledProcedure (time := "1/2")),
    ("stale slow terminal", coupledProcedure (gradualSlow := "3/4"))]
  for (name, changed) in controls do
    unless (checkedCoupled changed).isNone do
      throw (IO.userError s!"Accepted {name}")
    IO.println s!"Coupled coverage refused {name}"
  IO.println "Coupled coverage accepted the matching decoded procedure"

private def inverseHistories : SharedAgePosteriorPublication.Histories :=
  ⟨⟨"gradual", .object [], [], []⟩, ⟨"pulsed", .object [], [], []⟩⟩

private def countTerm (observation partition history : String) (weight : ℚ) :
    GeoLean.Statistics.E2EFossilCounts.Term :=
  ⟨⟨observation, partition, "group", "taxon", 0, .uncensored⟩, history, "taxon", 0, weight⟩

private def fitCounts : SharedAgePosteriorPublication.Counts :=
  ⟨⟨[], [], []⟩, [countTerm "fitted" "fit" "gradual" (1/2), countTerm "fitted" "fit" "pulsed" 1]⟩

private def heldOutCounts : SharedAgePosteriorPublication.Counts :=
  { fitCounts with terms := fitCounts.terms ++ [countTerm "held-out" "confirmation" "gradual" 0] }

private def prior : List (String × ℚ) := [("gradual", 1/4), ("pulsed", 3/4)]

private noncomputable def readouts (name : String) : ℝ := if name = "gradual" then 3/4 else 1/4

private theorem firstCount : GeoLean.Statistics.E2EFossilPosterior.originalCountProduct fitCounts.terms "gradual" = 1/2 := by
  change ((((1/2 : ℚ) : ℝ) * GeoLean.Statistics.PoissonCountBounds.probability 0 0 .uncensored + 0) * 1) = _
  norm_num [GeoLean.Statistics.PoissonCountBounds.probability, GeoLean.Statistics.PoissonCountBounds.countScale]

private theorem secondCount : GeoLean.Statistics.E2EFossilPosterior.originalCountProduct fitCounts.terms "pulsed" = 1 := by
  change ((((1 : ℚ) : ℝ) * GeoLean.Statistics.PoissonCountBounds.probability 0 0 .uncensored + 0) * 1) = _
  norm_num [GeoLean.Statistics.PoissonCountBounds.probability, GeoLean.Statistics.PoissonCountBounds.countScale]

theorem paired_weight_uses_readouts_and_counts : posteriorWeight inverseHistories fitCounts prior readouts "gradual" = 1/3 := by
  have firstPrior : SharedAgePosteriorPublication.weight prior "gradual" = 1/4 := by decide +kernel
  have secondPrior : SharedAgePosteriorPublication.weight prior "pulsed" = 3/4 := by decide +kernel
  have distinct : ("pulsed" : String) ≠ "gradual" := by decide +kernel
  norm_num [posteriorWeight, SharedAgePosteriorPublication.normalizer, firstPrior, secondPrior, distinct,
    SharedAgePosteriorPublication.Histories.names, SharedAgePosteriorPublication.fittedMass,
    GeoLean.UQ.CalibratedPosteriorBounds.weightedMass, inverseHistories, readouts, firstCount, secondCount]

theorem held_out_count_cannot_change_fitted_weight :
    posteriorWeight inverseHistories heldOutCounts prior readouts "gradual" = 1/3 := by
  have same : GeoLean.Statistics.E2EFossilPosterior.fittedRows heldOutCounts.terms =
      GeoLean.Statistics.E2EFossilPosterior.fittedRows fitCounts.terms := by decide +kernel
  have masses : SharedAgePosteriorPublication.fittedMass heldOutCounts readouts =
      SharedAgePosteriorPublication.fittedMass fitCounts readouts := by
    funext history
    simp only [SharedAgePosteriorPublication.fittedMass,
      GeoLean.Statistics.E2EFossilPosterior.originalCountProduct_congr same history]
  rw [← paired_weight_uses_readouts_and_counts]
  simp only [posteriorWeight, SharedAgePosteriorPublication.normalizer, masses]

theorem selected_history_order : HistoryOrder design inverseHistories.names := by decide +kernel

theorem swapped_history_order_refused : ¬ HistoryOrder design inverseHistories.names.reverse := by decide +kernel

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
#print axioms paired_weight_uses_readouts_and_counts
#print axioms held_out_count_cannot_change_fitted_weight
#print axioms selected_history_order
#print axioms swapped_history_order_refused

end GeoLean.SharedStudyCoverageFixture

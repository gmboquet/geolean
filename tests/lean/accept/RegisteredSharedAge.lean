import GeoLean.Dynamics.SharedAgePosteriorPublication
import GeoLean.Wire.CanonicalCompleteness

/-! A constant-slope reservoir with one fitted and one withheld reading.
Only the first continuum cell includes the fitted readout. -/
namespace RegisteredSharedAgeFixture

open GeoLean.Wire (Value)
open GeoLean.Dynamics.ForcedSharedAgeSupport
open GeoLean.Dynamics.ForcedSharedAgeSupport.FittedReadouts
open GeoLean.Dynamics.FEMForcingTransfer (Registration)
open GeoLean.FEM.AnisotropicSource (EnergyDual Packet)

private def fields (entries : List (String × String)) : List (String × Value) :=
  entries.map fun (key, value) => (key, .string value)

private def pair (first second : String) : Value := .array [.string first, .string second]

private def coordinates (slow fast : String) : Value :=
  .object (fields [("slow", slow), ("fast", fast)])

private def history (center lower upper : String) : Value :=
  let rate (offset : String) : Value :=
    .object (fields [("self_rate", "0/1"), ("other_rate", "0/1"), ("offset", offset)])
  let model : Value := .object [("slow", rate center), ("fast", rate "0/1")]
  let band : Value := .object (fields [("lower", "-4/1"), ("upper", "4/1")])
  let domain : Value := .object [("slow", band), ("fast", band)]
  let gronwall : Value := .object ([("series_degree", .integer 0)] ++
    fields [("growth_bound", "1/1"), ("accuracy_bound", "1/1")])
  let readouts : Value := .object [("linear", .array [pair "1/1" "0/1", pair "0/1" "1/1"]),
    ("offset", pair "0/1" "0/1")]
  let source : Value := .object (fields [("format", "scicert-e2e-affine-source/0.1"), ("case_id", "fixture"),
    ("initial_time", "0/1"), ("final_time", "1/1")] ++ [
    ("model", model), ("domain", domain), ("initial_state", coordinates "0/1" "0/1"),
    ("macro_steps", .integer 1), ("micro_steps", .integer 1), ("reference_series_degree", .integer 0),
    ("observation_times", pair "0/1" "1/1"), ("observation", readouts), ("gronwall", gronwall)])
  let stage : Value := .object (fields [("stage_digest", "stage"), ("state_digest", "state"), ("start", "0/1"),
    ("end", "1/1"), ("slow_state", center), ("defect_bound", "0/1"), ("roundoff_bound", "0/1")] ++
    [("micro_steps", .integer 1), ("fast_states", pair "0/1" "0/1")])
  let witness : Value := .object (fields [("format", "scicert-multirate-coupling/0.1"),
    ("scheme", "frozen-slow-fast-micro-slow-macro/v1"), ("model_digest", "model"),
    ("initial_time", "0/1"), ("initial_slow", "0/1"), ("initial_fast", "0/1"), ("initial_error", "0/1")] ++
    [("models", model), ("domain", domain), ("stages", .array [stage]), ("events", .array []),
      ("gronwall", gronwall)])
  let trajectory : Value := .array [
    .object (fields [("time", "0/1"), ("slow", "0/1"), ("fast", "0/1")]),
    .object (fields [("time", "1/1"), ("slow", center), ("fast", "0/1")])]
  let observed : Value := .array [
    .object [("time", .string "0/1"), ("values", pair "0/1" "0/1")],
    .object [("time", .string "1/1"), ("values", pair center "0/1")]]
  let producer : Value := .object (fields [("format", "scicert-e2e-producer-output/0.1"), ("case_id", "fixture"),
    ("source_digest", "source"), ("implementation", "explicit-euler-frozen-slow-fast-micro-slow-macro/v1")] ++ [
    ("execution", .object [("status", .string "COMPLETED")]),
    ("trajectory", trajectory), ("candidate_field", trajectory), ("raw_observations", observed),
    ("dynamics_witness", witness), ("not_established", .array []),
    ("verification", .object (fields [("status", "BOUND_VERIFIED"), ("final_time", "1/1"),
      ("trajectory_error", "0/1")]))])
  let forcing : Value := .object (fields [("format", "scicert-e2e-forcing-enclosure/0.1"), ("source_digest", "forcing"),
    ("component", "slow")] ++ [("stages", .array [.object (fields
      [("stage_digest", "stage"), ("exchange_lag", "1/1"), ("lower", lower), ("upper", upper)])])])
  .object (fields [("format", "scicert-forced-multirate-history/0.1"), ("history_digest", "history"),
    ("output_tolerance", "1/1")] ++ [("source", source), ("producer_output", producer),
      ("forcing_enclosure", forcing)])

private def alignment : Value := .object (fields [
  ("format", "scicert-e2e-shared-bp-acquisition-alignment/8"),
  ("fit_witness", "inner-shared-age-witness/v1"), ("target_projection", "fitted-posterior-sampler/v1"),
  ("continuum_support_partition", "closed-dyadic-cells-of-verified-continuum-enclosure/v1"),
  ("candidate_forcing_law", "shift-registered-forcing-by-candidate-offset/v1")] ++
  [("continuum_dyadic_depth", .integer 1), ("posterior_model", .object (fields [
    ("age_law", "independent-original-uniform-integer-bp-groups/v1"),
    ("readout_event", "all-fitted-affine-readouts-in-registered-bands/v1"),
    ("count_law", "fitted-counts-independent-of-ages-and-continuum-given-history/v1")] ++
    [("history_prior", .object (fields [("gradual", "1/2"), ("pulsed", "1/2")]))]))])

private def registration : Registration := ⟨"source", [1, 2], true, 1, 1, 1, 0⟩
private def zeroOutput : EnergyDual := ⟨0, [⟨0, 0⟩, ⟨0, 0⟩], 0, 0⟩
private def packet : Packet := ⟨⟨⟨[], [], [], 1, []⟩, [1, 2], [], []⟩, [], 0, some zeroOutput⟩
private def roster : List Group :=
  [⟨100, 100, 100, 1, [⟨1, false, 1, 0⟩], "fit"⟩,
   ⟨101, 101, 101, 1, [⟨1, false, 4, 0⟩], "confirmation"⟩]
private def firstCell : FitCell := ⟨(0, 1/2), history "5/4" "1/1" "3/2", [[100], []]⟩
private def secondCell : FitCell := ⟨(1/2, 1), history "7/4" "3/2" "2/1", [[], []]⟩

private def project (lo hi : ℚ) (rows : List FitCell) : Option (List (ℚ × ℚ)) :=
  let original := history "1/1" "1/1" "1/1"
  replayFitCells 128 256 alignment original original registration packet lo hi (some roster) rows

set_option maxHeartbeats 4000000 in
theorem keeps_only_fitted_cell : project 0 1 [firstCell, secondCell] = some [(0, 1/2)] := by decide +kernel

theorem missing_cell_refused : project 0 1 [firstCell] = none := by decide +kernel

theorem invented_support_refused :
    project 0 1 [firstCell, { secondCell with outerAges := [[100], []] }] = none := by decide +kernel

theorem exact_cell_checked :
    project 0 0 [⟨(0, 0), history "1/1" "1/1" "1/1", [[100], []]⟩] = some [(0, 0)] := by decide +kernel

theorem exact_cell_has_witness :
    let original := history "1/1" "1/1" "1/1"
    replayCellWitness 128 256 original original original registration packet 0 0
      (some roster) [some 100, none] = some () := by decide +kernel

#print axioms keeps_only_fitted_cell
#print axioms missing_cell_refused
#print axioms invented_support_refused
#print axioms exact_cell_checked
#print axioms exact_cell_has_witness

section FitPublication

open GeoLean.Wire
open GeoLean.Dynamics.SharedAgeFitPublication (Context Custody CellInput HistoryInput Fit replay
  original_fit_publication)
open GeoLean.Dynamics.FEMForcingTransfer (QoI)
open GeoLean.FEM.MixedSquareQoI

private def registeredHistory (name offset : String) : Value :=
  .object (fields [("history_id", name), ("slow_offset", offset), ("fast_offset", "0/1")] ++
    [("registered_before_outcomes", .bool true), ("poisson_rate", .object [])])

private def protocol : Value := .object [
  ("identity", .object (fields [("algorithm", "scicert-canonical-json-sha256-domain"), ("digest", "protocol")])),
  ("inputs", .array [.object (fields [("id", "shared-bp-age-alignment"),
    ("role", "registered-shared-bp-acquisition-alignment"), ("sha256", "alignment")])]),
  ("candidates", .array [registeredHistory "gradual" "1/1", registeredHistory "pulsed" "3/1"])]

private def context : Context :=
  ⟨128, 256, protocol, alignment, history "1/1" "0/1" "2/1", registration, packet, 0, 1,
    [⟨100, 100, 100, 1, [⟨1, false, 3/2, 1/2⟩], "fit"⟩,
     ⟨101, 101, 101, 1, [⟨1, false, 4, 0⟩], "confirmation"⟩]⟩

private def custody : Custody := ⟨"alignment", "packet", "identification"⟩

private def gradual : HistoryInput :=
  ⟨"gradual", context.base, [[100], []],
    [⟨firstCell, [some 100, none]⟩, ⟨{secondCell with outerAges := [[100], []]}, [some 100, none]⟩]⟩

private def pulsed : HistoryInput :=
  ⟨"pulsed", history "3/1" "2/1" "4/1", [[100], [101]],
    [⟨⟨(0, 1/2), history "13/4" "3/1" "7/2", [[], []]⟩, [none, none]⟩,
     ⟨⟨(1/2, 1), history "15/4" "7/2" "4/1", [[], [101]]⟩, [none, none]⟩]⟩

private def reportBytes : List UInt8 := Canonical.toBytes (r#"{
  "format": "scicert-e2e-shared-age-inverse-uq/1",
  "protocol_digest": "protocol",
  "alignment_sha256": "alignment",
  "continuum_fem_packet_sha256": "packet",
  "identification_sha256": "identification",
  "continuum_dyadic_depth": 1,
  "fit_support": {
    "status": "NONEMPTY_WITNESSED",
    "target": "registered_continuum_fem_qoi",
    "semantics": "OUTER_ENCLOSURE",
    "criterion": "FIT_AND_CALIBRATION_AFFINE_READOUT_BANDS",
    "retained_histories": ["gradual"],
    "fit_attained_histories": ["gradual"],
    "cell_indices_by_history": {"gradual": [0, 1], "pulsed": []},
    "outer_union_of_closed_cells": [{"lower": "0/1", "upper": "1/2"}, {"lower": "1/2", "upper": "1/1"}],
    "confirmation_used_in_fit": false
  },
  "fitted_posterior": {
    "status": "BOUNDED",
    "normalizer": {"lower": "1/2", "upper": "1/2"},
    "history_probabilities": {
      "gradual": {"lower": "1/1", "upper": "1/1"},
      "pulsed": {"lower": "0/1", "upper": "0/1"}
    },
    "posterior_sha256": "posterior"
  }
}"#).toList

private def intervalValue (lower upper : String) : Value :=
  .object (fields [("lower", lower), ("upper", upper)])

private def report : Value := .object (
  fields [("format", "scicert-e2e-shared-age-inverse-uq/1"), ("protocol_digest", "protocol"),
    ("alignment_sha256", "alignment"), ("continuum_fem_packet_sha256", "packet"),
    ("identification_sha256", "identification")] ++
  [("continuum_dyadic_depth", .integer 1),
   ("fit_support", .object (
      fields [("status", "NONEMPTY_WITNESSED"), ("target", "registered_continuum_fem_qoi"),
        ("semantics", "OUTER_ENCLOSURE"), ("criterion", "FIT_AND_CALIBRATION_AFFINE_READOUT_BANDS")] ++
      [("retained_histories", .array [.string "gradual"]),
       ("fit_attained_histories", .array [.string "gradual"]),
       ("cell_indices_by_history", .object [("gradual", .array [.integer 0, .integer 1]), ("pulsed", .array [])]),
       ("outer_union_of_closed_cells", .array [intervalValue "0/1" "1/2", intervalValue "1/2" "1/1"]),
       ("confirmation_used_in_fit", .bool false)])),
   ("fitted_posterior", .object [
      ("status", .string "BOUNDED"), ("normalizer", intervalValue "1/2" "1/2"),
      ("history_probabilities", .object [("gradual", intervalValue "1/1" "1/1"), ("pulsed", intervalValue "0/1" "0/1")]),
      ("posterior_sha256", .string "posterior")])])

private def expected : InversePublication.Projection :=
  ⟨"NONEMPTY_WITNESSED", "OUTER_ENCLOSURE", ["gradual"], ["gradual"],
    [("gradual", [0, 1]), ("pulsed", [])], [(0, 1/2), (1/2, 1)], false⟩

set_option maxHeartbeats 18000000
set_option maxRecDepth 40000

private theorem parsed_report_sound (raw : List UInt8) (value : Value)
    (agrees : (parseBytes raw {}).toOption.any (fun decoded => Canonical.valueEq decoded value) = true) :
    Grammar.ByteDocument raw value := by
  cases parsed : parseBytes raw {} with
  | error _ => simp [parsed, Except.toOption] at agrees
  | ok decoded =>
    have matched : Canonical.valueEq decoded value = true := by
      simpa [parsed, Except.toOption] using agrees
    exact (Canonical.valueEq_iff decoded value).mp matched ▸
      (Grammar.decoder_sound raw {} decoded parsed).1

theorem original_report_parses : Grammar.ByteDocument reportBytes report :=
  parsed_report_sound reportBytes report (by decide +kernel)

theorem reported_fit_replayed : replay context custody [gradual, pulsed] report = some expected := by
  decide +kernel

theorem omitted_history_refused : replay context custody [gradual] report = none := by decide +kernel

theorem omitted_outer_cell_refused :
    (InversePublication.changeFit report "outer_union_of_closed_cells" InversePublication.changedCells).bind
      (replay context custody [gradual, pulsed]) = none := by decide +kernel

theorem stale_history_mask_refused :
    (InversePublication.changeFit report "cell_indices_by_history" (fun _ =>
      some (.object [("gradual", .array [.integer 0]), ("pulsed", .array [])]))).bind
      (replay context custody [gradual, pulsed]) = none := by decide +kernel

theorem substituted_history_model_refused :
    replay context custody [gradual, {pulsed with trajectory := gradual.trajectory}] report = none := by
  decide +kernel

theorem exact_attainable_label_refused :
    (InversePublication.changeFit report "semantics" (fun _ => some (.string "EXACT_ATTAINABLE_SET"))).bind
      (replay context custody [gradual, pulsed]) = none := by decide +kernel

theorem confirmation_filter_refused :
    (InversePublication.changeFit report "confirmation_used_in_fit" (fun _ => some (.bool true))).bind
      (replay context custody [gradual, pulsed]) = none := by decide +kernel

theorem substituted_packet_refused :
    replay context {custody with femPacket := "foreign"} [gradual, pulsed] report = none := by decide +kernel

theorem incomplete_witness_refused :
    replay context custody [{gradual with cells := gradual.cells.map fun row =>
      {row with chosenAges := [none, none]}}, pulsed] report = none := by decide +kernel

private theorem zero_quantity_enclosed : QoI context.packet context.lower context.upper := by
  have zeroWeights : weights zeroOutput = fun _ _ => 0 := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  have zeroGradient : piecewise (fun _ _ => 0) = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [piecewise_pairing]
    norm_num [pairMoment]
  have zero (state : GeoLean.FEM.MixedSquareProblem.Space) : output zeroOutput state = 0 := by
    rw [output, zeroWeights, zeroGradient]
    norm_num [zeroOutput]
  simpa only [QoI, context, packet, Enclosure, zero, Rat.cast_zero, Rat.cast_one] using
    (show (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 by norm_num)

theorem observed_fit_witness_and_exclusion : Fit context gradual ∧ ¬ Fit context pulsed := by
  have verified := (original_fit_publication original_report_parses zero_quantity_enclosed reported_fit_replayed).2
  constructor
  · obtain ⟨input, member, named, fit⟩ := verified.witnessed "gradual" (by simp [expected])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact fit
    · simp [pulsed] at named
  · intro fits
    obtain ⟨_, _, _, _, retained, _⟩ := verified.outer pulsed (by simp) fits
    simp [pulsed, expected] at retained

#print axioms original_report_parses
#print axioms reported_fit_replayed
#print axioms omitted_history_refused
#print axioms omitted_outer_cell_refused
#print axioms stale_history_mask_refused
#print axioms substituted_history_model_refused
#print axioms exact_attainable_label_refused
#print axioms confirmation_filter_refused
#print axioms substituted_packet_refused
#print axioms incomplete_witness_refused
#print axioms observed_fit_witness_and_exclusion

end FitPublication

section PosteriorPublication

open GeoLean.Dynamics
open GeoLean.Dynamics.SharedAgePosteriorPublication
open GeoLean.UQ.CalibratedPosteriorBounds (MassBound)
open GeoLean.Statistics
open GeoLean.Statistics.E2EFossilPosterior (fittedHistoryBand originalCountProduct)

private def posteriorCustody : InversePublication.PosteriorCustody :=
  ⟨"protocol", "alignment", "packet", 1, "identification", "posterior"⟩
private def historiesPair : Histories := ⟨gradual, pulsed⟩
private def ages : List InnerAges := [⟨[[100]], [[]]⟩, ⟨[[100]], [[]]⟩]

private def countTerm (name partition history : String) (factor : ℚ) : E2EFossilCounts.Term :=
  ⟨⟨name, partition, "age", "taxon", 0, .uncensored⟩, history, "taxon", 0, factor⟩

private def countData (factor lower upper : ℚ) : Counts :=
  ⟨⟨[], [], [⟨"count", "gradual", lower, upper⟩, ⟨"count", "pulsed", 1, 1⟩, ⟨"held", "gradual", 0, 0⟩]⟩,
    [countTerm "count" "fit" "gradual" factor, countTerm "count" "fit" "pulsed" 1,
      countTerm "held" "confirmation" "gradual" 0]⟩

private def positiveCounts : Counts := countData 1 1 1
private def positivePosterior : InversePublication.PosteriorProjection :=
  ⟨"BOUNDED", (1/2, 1/2), some [("gradual", (1, 1)), ("pulsed", (0, 0))]⟩

private def verify (counts : Counts) (document : Value) : Option InversePublication.PosteriorProjection :=
  SharedAgePosteriorPublication.replay context posteriorCustody historiesPair counts ages document

set_option maxHeartbeats 40000000
set_option maxRecDepth 40000

theorem positive_posterior_replayed : verify positiveCounts report = some positivePosterior := by
  decide +kernel

private def unnormalizedReport (status upper : String) : Option Value := do
  let withoutProbabilities ← InversePublication.changePosterior report "history_probabilities" .null
  let withStatus ← InversePublication.changePosterior withoutProbabilities "status" (.string status)
  InversePublication.changePosterior withStatus "normalizer" (intervalValue "0/1" upper)

theorem zero_posterior_replayed :
    (unnormalizedReport "ZERO_EVIDENCE" "0/1").bind (verify (countData 0 0 0)) =
      some ⟨"ZERO_EVIDENCE", (0, 0), none⟩ := by decide +kernel

theorem unresolved_normalizer_replayed :
    (unnormalizedReport "POSITIVE_NORMALIZER_UNRESOLVED" "1/2").bind (verify (countData 1 0 1)) =
      some ⟨"POSITIVE_NORMALIZER_UNRESOLVED", (0, 1/2), none⟩ := by decide +kernel

theorem second_cell_uncertainty_preserved :
    (unnormalizedReport "POSITIVE_NORMALIZER_UNRESOLVED" "1/2").bind
      (SharedAgePosteriorPublication.replay context posteriorCustody historiesPair positiveCounts
        [⟨[[100]], [[]]⟩, ⟨[[]], [[]]⟩]) =
      some ⟨"POSITIVE_NORMALIZER_UNRESOLVED", (0, 1/2), none⟩ := by decide +kernel

theorem changed_normalizer_refused :
    (InversePublication.changePosterior report "normalizer" (intervalValue "1/2" "3/4")).bind
      (verify positiveCounts) = none := by decide +kernel

theorem changed_probabilities_refused :
    (InversePublication.changePosterior report "history_probabilities"
      (.object [("gradual", intervalValue "1/2" "1/1"), ("pulsed", intervalValue "0/1" "0/1")])).bind
      (verify positiveCounts) = none := by decide +kernel

theorem probabilities_without_positive_bound_refused :
    (InversePublication.changePosterior report "normalizer" (intervalValue "0/1" "1/2")).bind
      (verify (countData 1 0 1)) = none := by decide +kernel

theorem changed_posterior_digest_refused :
    SharedAgePosteriorPublication.replay context {posteriorCustody with posterior := "foreign"}
      historiesPair positiveCounts ages report = none := by decide +kernel

theorem omitted_posterior_cell_refused :
    SharedAgePosteriorPublication.replay context posteriorCustody historiesPair positiveCounts (ages.take 1) report =
      none := by decide +kernel

private theorem positive_count_bounds (name : String) (named : name ∈ historiesPair.names) :
    MassBound (fittedHistoryBand positiveCounts.publication positiveCounts.terms name)
      (originalCountProduct positiveCounts.terms name) := by
  have casesOfName : name = "gradual" ∨ name = "pulsed" := by
    simpa [Histories.names, historiesPair, gradual, pulsed] using named
  have products : originalCountProduct positiveCounts.terms "gradual" = 1 ∧
      originalCountProduct positiveCounts.terms "pulsed" = 1 := by
    constructor <;> change ((((1 : ℚ) : ℝ) * PoissonCountBounds.probability 0 0 .uncensored + 0) * 1) = 1
    all_goals norm_num [PoissonCountBounds.probability, PoissonCountBounds.countScale]
  rcases casesOfName with rfl | rfl
  · rw [show fittedHistoryBand positiveCounts.publication positiveCounts.terms "gradual" = (1, 1) by decide +kernel,
      products.1]
    constructor <;> norm_num
  · rw [show fittedHistoryBand positiveCounts.publication positiveCounts.terms "pulsed" = (1, 1) by decide +kernel,
      products.2]
    constructor <;> norm_num

theorem posterior_certified_on_physical_pair :
    GeoLean.Wire.Grammar.ByteDocument reportBytes report ∧
    Consequences context posteriorCustody historiesPair positiveCounts report positivePosterior :=
  ⟨original_report_parses,
    SharedAgePosteriorPublication.replay_sound zero_quantity_enclosed positive_count_bounds positive_posterior_replayed⟩

#print axioms positive_posterior_replayed
#print axioms zero_posterior_replayed
#print axioms unresolved_normalizer_replayed
#print axioms second_cell_uncertainty_preserved
#print axioms changed_normalizer_refused
#print axioms changed_probabilities_refused
#print axioms probabilities_without_positive_bound_refused
#print axioms changed_posterior_digest_refused
#print axioms omitted_posterior_cell_refused
#print axioms posterior_certified_on_physical_pair

end PosteriorPublication

end RegisteredSharedAgeFixture

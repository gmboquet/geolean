import GeoLean.Dynamics.ForcedSharedAgeSupport

/-! A constant-slope reservoir with one fitted and one withheld reading.
Only the first continuum cell includes the fitted readout. -/
namespace RegisteredSharedAgeFixture

open GeoLean.Wire (Value)
open GeoLean.Dynamics.ForcedSharedAgeSupport
open GeoLean.Dynamics.ForcedSharedAgeSupport.FittedReadouts
open GeoLean.Dynamics.FEMForcingTransfer (Registration)
open GeoLean.FEM.AnisotropicSource (Packet)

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
  [("continuum_dyadic_depth", .integer 1)])

private def registration : Registration := ⟨"source", [1, 2], true, 1, 1, 1, 0⟩
private def packet : Packet := ⟨⟨⟨[], [], [], 1, []⟩, [1, 2], [], []⟩, [], 0, none⟩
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

#print axioms keeps_only_fitted_cell
#print axioms missing_cell_refused
#print axioms invented_support_refused
#print axioms exact_cell_checked

end RegisteredSharedAgeFixture

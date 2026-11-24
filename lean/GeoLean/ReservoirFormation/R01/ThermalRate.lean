import GeoLean.Statistics.PoissonCountBounds
import GeoLean.Wire.Fields
import GeoLean.Wire.Graph.EnvelopeTypes

/-! One source-rock stage of the equilibrium geothermal Arrhenius model.
This route checks the direct reciprocal Taylor bounds used when the
activation-to-temperature ratio is at most one. The host authenticates
the original bytes and independently establishes the residence time. -/
namespace GeoLean.ReservoirFormation.R01.ThermalRate

open GeoLean.Wire GeoLean.Wire.Fields
open GeoLean.Statistics.PoissonCountBounds (expNegativeBand expNegativeBand_sound partialExp)

structure Stage where
  frequency : ℚ
  activation : ℚ
  burial : ℚ
  surface : ℚ
  gradient : ℚ
  deriving DecidableEq, Repr

def Stage.temperature (stage : Stage) : ℚ :=
  stage.surface + stage.gradient * stage.burial

def Stage.exponent (stage : Stage) : ℚ :=
  stage.activation / stage.temperature

def Stage.Valid (stage : Stage) : Prop :=
  0 < stage.frequency ∧ 0 < stage.activation ∧
  0 ≤ stage.burial ∧ 0 < stage.surface ∧ 0 ≤ stage.gradient ∧
  stage.exponent ≤ 1 ∧ 0 < partialExp 33 stage.exponent

instance (stage : Stage) : Decidable stage.Valid :=
  inferInstanceAs (Decidable (_ ∧ _))

def Stage.rateBand (stage : Stage) : ℚ × ℚ :=
  let bounds := expNegativeBand stage.exponent
  (stage.frequency * bounds.1, stage.frequency * bounds.2)

noncomputable def Stage.rate (stage : Stage) : ℝ :=
  (stage.frequency : ℝ) * Real.exp (-(stage.exponent : ℝ))

private theorem Stage.rateBand_sound (stage : Stage) (valid : stage.Valid) :
    ((stage.rateBand.1 : ℚ) : ℝ) ≤ stage.rate ∧ stage.rate ≤ ((stage.rateBand.2 : ℚ) : ℝ) := by
  obtain ⟨frequency, activation, burial, surface, gradient, exponent, series⟩ := valid
  have positiveTemperature : 0 < stage.temperature :=
    add_pos_of_pos_of_nonneg surface (mul_nonneg gradient burial)
  have nonnegative : 0 ≤ stage.exponent := div_nonneg activation.le positiveTemperature.le
  have ratio : stage.exponent / 34 < 1 := by linarith
  have frequencyReal : 0 ≤ (stage.frequency : ℝ) := by exact_mod_cast frequency.le
  obtain ⟨lower, upper⟩ := expNegativeBand_sound stage.exponent nonnegative ratio series
  exact ⟨by simpa [Stage.rateBand, Stage.rate] using mul_le_mul_of_nonneg_left lower frequencyReal,
    by simpa [Stage.rateBand, Stage.rate] using mul_le_mul_of_nonneg_left upper frequencyReal⟩

structure Original where
  measuredDigest : String
  bytes : List UInt8

structure Documents where
  request : Original
  model : Original
  report : Original

def Documents.pins (documents : Documents) : List String :=
  [documents.request.measuredDigest, documents.model.measuredDigest, documents.report.measuredDigest]

structure Selected where
  pins : List String
  chronology : String
  formation : String
  datedHistory : String
  thermalHistory : String
  olderEvent : String
  youngerEvent : String
  stageIndex : Nat

structure Parsed where
  stage : Stage
  reportedTemperature : ℚ
  reportedRate : ℚ × ℚ

private def same (p : Prop) [Decidable p] : Option Unit :=
  if p then some () else none

private def at? (value : Value) (name : String) : Option Value :=
  match value with
  | .object fields => field? fields name
  | _ => none

private def q (object : List (String × Value)) (name : String) : Option ℚ :=
  field? object name >>= rational? 96

private def modelKeys := ["format", "law", "formation", "initial_unconverted_fraction", "observable",
  "observation_method", "initial_organic_potential_kg_per_tonne", "histories"]

private def reportKeys := ["format", "status", "resolution", "request_id", "request_sha256", "formation",
  "chronology", "chronology_resolution", "burial_chronology_support", "timeline_events", "model",
  "source_digests", "scenarios", "observable", "observations", "shared_fit_or_tuned_heldout_families",
  "heldout_families_disjoint", "numerics", "initial_organic_potential_kg_per_tonne",
  "physical_law_calibration_established", "native_kernel_checked", "charge_migration_established",
  "organic_facies_deposition_established", "source_rock_presence_established",
  "trap_seal_preservation_established", "reservoir_presence_established", "production_established",
  "qualification_status"]

private def decodeScope (selected : Selected) (documents : Documents) (limits : Limits) : Option Parsed := do
  let request ← decodeBytes (object? ["format", "request_id", "formation", "chronology",
    "checkpoints_oldest_first", "model", "observations"]) documents.request.bytes limits
  let model ← decodeBytes (object? modelKeys) documents.model.bytes limits
  let report ← decodeBytes (object? reportKeys) documents.report.bytes limits
  field? request "format" >>= literal? "scicert-basin-thermal-history-request/1"
  field? model "format" >>= literal? "scicert-source-rock-thermal-histories/1"
  field? report "format" >>= literal? "scicert-basin-thermal-history-result/1"
  field? model "law" >>= literal? "first-order-Arrhenius/equilibrium-geothermal-gradient/1"
  field? model "initial_unconverted_fraction" >>= literal? "1/1"
  field? report "status" >>= literal? "OPEN"
  field? report "qualification_status" >>= literal? "NOT_QUALIFIED"
  field? report "burial_chronology_support" >>= literal? "fit-dated-controls-only"
  field? report "request_sha256" >>= literal? documents.request.measuredDigest
  let _ ← [request, model, report].mapM (fun fields => field? fields "formation" >>= literal? selected.formation)
  let _ ← [request, report].mapM (fun fields => do
    field? fields "chronology" >>= literal? selected.chronology
    field? fields "model" >>= literal? documents.model.measuredDigest)
  let .array sources ← field? report "source_digests" | none
  let .string observable ← field? model "observable" | none
  let .string requestId ← field? request "request_id" | none
  same (observable ∈ ["transformed-fraction", "vitrinite-reflectance-percent"] ∧
    field? report "observable" = some (.string observable) ∧
    field? report "request_id" = some (.string requestId) ∧
    field? report "initial_organic_potential_kg_per_tonne" = field? model "initial_organic_potential_kg_per_tonne" ∧
    .string selected.chronology ∈ sources ∧ .string documents.model.measuredDigest ∈ sources)
  let .array timeline ← field? request "checkpoints_oldest_first" | none
  same (timeline.length ≤ 25 ∧ timeline.Nodup ∧ field? report "timeline_events" = some (.array timeline) ∧
    timeline[selected.stageIndex]? = some (.string selected.olderEvent) ∧
    timeline[selected.stageIndex + 1]? = some (.string selected.youngerEvent))
  let .array histories ← field? model "histories" | none
  same (histories.length ≤ 16)
  let [history] := histories.filter (fun record => at? record "id" == some (.string selected.thermalHistory)) | none
  let chosen ← object? ["id", "frequency_per_year", "activation_temperature_K", "observation_operator", "stages"] history
  let .array stages ← field? chosen "stages" | none
  same (stages.length + 1 = timeline.length)
  let stage ← stages[selected.stageIndex]? >>= object? ["older_event", "younger_event", "burial_m",
    "surface_K", "gradient_K_per_m"]
  field? stage "older_event" >>= literal? selected.olderEvent
  field? stage "younger_event" >>= literal? selected.youngerEvent
  let parameters : Stage := ⟨← q chosen "frequency_per_year", ← q chosen "activation_temperature_K",
    ← q stage "burial_m", ← q stage "surface_K", ← q stage "gradient_K_per_m"⟩
  let historyOutput ← field? report "scenarios" >>= (at? · selected.datedHistory) >>= (at? · selected.thermalHistory)
  let .array temperatures ← at? historyOutput "temperature_kelvin" | none
  let .array rates ← at? historyOutput "rate_per_year" | none
  same (temperatures.length = stages.length ∧ rates.length = stages.length)
  let reportedTemperature ← temperatures[selected.stageIndex]? >>= rational? 4096
  let .array [lo, hi] ← rates[selected.stageIndex]? | none
  return ⟨parameters, reportedTemperature, (← rational? 4096 lo, ← rational? 4096 hi)⟩

private def RateBounds (parsed : Parsed) : Prop :=
  0 ≤ parsed.reportedRate.1 ∧ parsed.reportedRate.1 ≤ parsed.reportedRate.2 ∧
  parsed.reportedRate.2 ≤ parsed.stage.frequency ∧
  parsed.reportedRate.1 ≤ parsed.stage.rateBand.1 ∧ parsed.stage.rateBand.2 ≤ parsed.reportedRate.2

instance (parsed : Parsed) : Decidable (RateBounds parsed) :=
  inferInstanceAs (Decidable (_ ∧ _))

structure Checked (selected : Selected) (documents : Documents) (limits : Limits) where
  parsed : Parsed
  originals_exact : documents.pins = selected.pins
  scope_exact : decodeScope selected documents limits = some parsed
  valid : parsed.stage.Valid
  temperature_exact : parsed.reportedTemperature = parsed.stage.temperature
  rate_checked : RateBounds parsed

inductive Failure where
  | originalMismatch
  | scopeRejected
  | unsupportedStage
  | temperatureMismatch
  | rateEnclosureMismatch
  deriving DecidableEq, Repr

def check (selected : Selected) (documents : Documents) (limits : Limits) :
    Except Failure (Checked selected documents limits) :=
  let pins := selected.pins ++ [selected.chronology]
  if originals : documents.pins = selected.pins then
    if pins.Nodup ∧ pins.all Graph.digestSyntax = true then
      match decoded : decodeScope selected documents limits with
      | none => .error .scopeRejected
      | some parsed =>
        if valid : parsed.stage.Valid then
          if temperature : parsed.reportedTemperature = parsed.stage.temperature then
            if bound : RateBounds parsed then .ok ⟨parsed, originals, decoded, valid, temperature, bound⟩
            else .error .rateEnclosureMismatch
          else .error .temperatureMismatch
        else .error .unsupportedStage
    else .error .originalMismatch
  else .error .originalMismatch

theorem Checked.rate_enclosed {selected documents limits} (checked : Checked selected documents limits) :
    (checked.parsed.reportedRate.1 : ℝ) ≤ checked.parsed.stage.rate ∧
      checked.parsed.stage.rate ≤ (checked.parsed.reportedRate.2 : ℝ) := by
  obtain ⟨lower, upper⟩ := checked.parsed.stage.rateBand_sound checked.valid
  refine ⟨le_trans ?_ lower, le_trans upper ?_⟩
  · exact_mod_cast checked.rate_checked.2.2.2.1
  · exact_mod_cast checked.rate_checked.2.2.2.2

theorem Checked.dose_enclosed {selected documents limits} (checked : Checked selected documents limits)
    (elapsed : ℝ) (forward : 0 ≤ elapsed) :
    (checked.parsed.reportedRate.1 : ℝ) * elapsed ≤ checked.parsed.stage.rate * elapsed ∧
      checked.parsed.stage.rate * elapsed ≤ (checked.parsed.reportedRate.2 : ℝ) * elapsed :=
  ⟨mul_le_mul_of_nonneg_right checked.rate_enclosed.1 forward,
    mul_le_mul_of_nonneg_right checked.rate_enclosed.2 forward⟩

#print axioms Checked.temperature_exact
#print axioms Checked.rate_enclosed
#print axioms Checked.dose_enclosed

end GeoLean.ReservoirFormation.R01.ThermalRate

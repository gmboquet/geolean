import GeoLean.Oil.R04.ProducedWaterCarbon
import GeoLean.Scientific.Measures
import GeoLean.Wire.Fields

/-! Original Oil R04 vessel registration, trace and report. File selection,
SHA-256, instrument calibration, actual routing and field custody remain host
premises. The original wire does not carry the analyzer time series. -/
namespace GeoLean.Oil.R04.ProducedWaterCarbonSource

open GeoLean.Oil.R03.WellControlVolumes
open GeoLean.Oil.R04.ProducedWaterCarbon
open GeoLean.Wire GeoLean.Wire.Fields

structure Scope where
  site : String
  vessel : String
  frame : String
  epoch : String
  liquidBasis : String
  dryGasBasis : String
  aqueousStockSupport : String
  gasStockSupport : String
  deriving DecidableEq

structure Support where
  port : String
  throughput : String
  composition : String
  deriving DecidableEq

structure Pins where
  model : String
  calibration : String
  trace : String
  deriving DecidableEq

structure Selection where
  registration : String
  originals : Pins

structure Thresholds where
  absoluteBalance : ℚ
  discharged : ℚ
  vented : ℚ
  deriving DecidableEq

structure Registration where
  scope : Scope
  window : Window
  molarMass : ℚ
  lanes : Lanes Support
  limits : Thresholds
  originals : Pins
  deriving DecidableEq

structure Lane where
  support : Support
  measurement : Measurement
  deriving DecidableEq

structure Trace where
  scope : Scope
  window : Window
  model : String
  calibration : String
  opening : Stocks Band
  closing : Stocks Band
  lanes : Lanes Lane
  deriving DecidableEq

structure ReceiverProjection where
  support : Support
  volume : Band
  load : Band
  deriving DecidableEq

structure Result where
  registration : String
  originals : Pins
  scope : Scope
  window : Window
  loads : Lanes Band
  receiver : ReceiverProjection
  residual : Band
  limits : Thresholds
  balanceDecision : Decision
  dischargeDecision : Decision
  ventDecision : Decision
  decision : Decision
  deriving DecidableEq

def wireLimits : Limits := { bytes := 1048576, depth := 16, nodes := 16000 }

private def carbonBasis : String := "kg-inorganic-elemental-C"
private def laneKeys : List String := ["feed", "discharged", "vented", "recovered"]
private def supportKeys : List String := ["port_id", "throughput_support_id", "composition_support_id"]

private def isAlphaNumeric (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9')

private def identifier? : Value → Option String
  | .string text => do
    let first :: rest := text.toList | none
    guard (isAlphaNumeric first && rest.length < 128
      && rest.all (fun c => isAlphaNumeric c || ['_', '.', ':', '/', '-'].contains c))
    return text
  | _ => none

private def digest? : Value → Option String
  | .string text => do
    guard (GeoLean.Scientific.Measures.digestSyntax text)
    return text
  | _ => none

private def scope? (value : Value) : Option Scope := do
  let f ← object? ["site_id", "vessel_id", "frame_id", "time_epoch", "liquid_volume_basis", "dry_gas_basis",
    "aqueous_inventory_support_id", "gas_inventory_support_id"] value
  return ⟨← identifier? (← field? f "site_id"), ← identifier? (← field? f "vessel_id"),
    ← identifier? (← field? f "frame_id"), ← identifier? (← field? f "time_epoch"),
    ← identifier? (← field? f "liquid_volume_basis"), ← identifier? (← field? f "dry_gas_basis"),
    ← identifier? (← field? f "aqueous_inventory_support_id"),
    ← identifier? (← field? f "gas_inventory_support_id")⟩

private def supportFields? (f : List (String × Value)) : Option Support := do
  return ⟨← identifier? (← field? f "port_id"), ← identifier? (← field? f "throughput_support_id"),
    ← identifier? (← field? f "composition_support_id")⟩

private def support? (value : Value) : Option Support :=
  object? supportKeys value >>= supportFields?

private def pins? (value : Value) : Option Pins := do
  let f ← object? ["model", "calibration", "trace"] value
  return ⟨← digest? (← field? f "model"), ← digest? (← field? f "calibration"), ← digest? (← field? f "trace")⟩

private def window? : Value → Option Window
  | .array [start, finish] => do
    let first ← rational? 256 start
    let last ← rational? 256 finish
    if positive : first < last then some ⟨first, last, positive⟩ else none
  | _ => none

private def band? (bits : Nat) (nonnegative : Bool) : Value → Option Band
  | .array [lower, upper] => do
    let low ← rational? bits lower
    let high ← rational? bits upper
    guard (low ≤ high ∧ (nonnegative = true → 0 ≤ low))
    return ⟨low, high⟩
  | _ => none

private def lanes? (liquid gas : Value → Option α) (value : Value) : Option (Lanes α) := do
  let f ← object? laneKeys value
  return ⟨← liquid (← field? f "feed"), ← liquid (← field? f "discharged"),
    ← gas (← field? f "vented"), ← gas (← field? f "recovered")⟩

private def stocks? (value : Value) : Option (Stocks Band) := do
  let f ← object? ["aqueous_dic", "gas_co2"] value
  return ⟨← band? 256 true (← field? f "aqueous_dic"), ← band? 256 true (← field? f "gas_co2")⟩

def decodeRegistration (value : Value) : Option Registration := do
  let f ← object? ["format", "scope", "window_s", "carbon_basis", "carbon_molar_mass_kg_per_mol",
    "lanes", "limits_kg_c", "originals"] value
  literal? "scicert-oil-r04-produced-water-registration/1" (← field? f "format")
  literal? carbonBasis (← field? f "carbon_basis")
  let limits ← object? ["balance_abs", "discharged_max", "vented_max"] (← field? f "limits_kg_c")
  return ⟨← scope? (← field? f "scope"), ← window? (← field? f "window_s"),
    ← rational? 256 (← field? f "carbon_molar_mass_kg_per_mol"),
    ← lanes? support? support? (← field? f "lanes"),
    ⟨← rational? 256 (← field? limits "balance_abs"), ← rational? 256 (← field? limits "discharged_max"),
      ← rational? 256 (← field? limits "vented_max")⟩, ← pins? (← field? f "originals")⟩

private def lane? (isGas : Bool) (value : Value) : Option Lane := do
  let (meter, assay) := if isGas then ("integrated_dry_gas_mol", "flow_weighted_co2_mole_fraction")
    else ("integrated_liquid_m3", "flow_weighted_dic_kg_c_m3")
  let f ← object? ["support", meter, assay] value
  let composition ← match ← field? f assay with
    | .null => some none
    | band => some <$> band? 256 true band
  return ⟨← support? (← field? f "support"), ⟨← band? 256 true (← field? f meter), composition⟩⟩

def decodeTrace (value : Value) : Option Trace := do
  let f ← object? ["format", "scope", "window_s", "carbon_basis", "model_sha256", "calibration_sha256",
    "opening_kg_c", "closing_kg_c", "lanes"] value
  literal? "scicert-oil-r04-produced-water-trace/1" (← field? f "format")
  literal? carbonBasis (← field? f "carbon_basis")
  return ⟨← scope? (← field? f "scope"), ← window? (← field? f "window_s"),
    ← digest? (← field? f "model_sha256"), ← digest? (← field? f "calibration_sha256"),
    ← stocks? (← field? f "opening_kg_c"), ← stocks? (← field? f "closing_kg_c"),
    ← lanes? (lane? false) (lane? true) (← field? f "lanes")⟩

private def decision? : Value → Option Decision
  | .string "WITHIN_TOLERANCE" => some .within
  | .string "OUTSIDE_TOLERANCE" => some .outside
  | .string "UNRESOLVED" => some .unresolved
  | _ => none

def decodeResult (value : Value) : Option Result := do
  let f ← object? ["format", "registration_sha256", "originals", "scope", "window_s", "carbon_basis",
    "loads_kg_c", "water_receiver_projection", "checks", "decision",
    "native_kernel_checked", "physical_qualification_established"] value
  literal? "scicert-oil-r04-produced-water-carbon/1" (← field? f "format")
  literal? carbonBasis (← field? f "carbon_basis")
  let .bool false ← field? f "native_kernel_checked" | none
  let .bool false ← field? f "physical_qualification_established" | none
  let receiver ← object? (supportKeys ++ ["liquid_volume_m3", "dic_load_kg_c"]) (← field? f "water_receiver_projection")
  let checks ← object? ["balance", "discharged", "vented"] (← field? f "checks")
  let balance ← object? ["residual_kg_c", "absolute_tolerance_kg_c", "decision"] (← field? checks "balance")
  let discharge ← object? ["maximum_kg_c", "decision"] (← field? checks "discharged")
  let vent ← object? ["maximum_kg_c", "decision"] (← field? checks "vented")
  return ⟨← digest? (← field? f "registration_sha256"), ← pins? (← field? f "originals"),
    ← scope? (← field? f "scope"), ← window? (← field? f "window_s"),
    ← lanes? (band? 8192 true) (band? 8192 true) (← field? f "loads_kg_c"),
    ⟨← supportFields? receiver, ← band? 8192 true (← field? receiver "liquid_volume_m3"),
      ← band? 8192 true (← field? receiver "dic_load_kg_c")⟩,
    ← band? 8192 false (← field? balance "residual_kg_c"),
    ⟨← rational? 256 (← field? balance "absolute_tolerance_kg_c"),
      ← rational? 256 (← field? discharge "maximum_kg_c"),
      ← rational? 256 (← field? vent "maximum_kg_c")⟩,
    ← decision? (← field? balance "decision"), ← decision? (← field? discharge "decision"),
    ← decision? (← field? vent "decision"), ← decision? (← field? f "decision")⟩

def Admitted (selected : Selection) (registration : Registration) (trace : Trace) : Prop :=
  registration.originals = selected.originals ∧
  [selected.registration, selected.originals.model, selected.originals.calibration, selected.originals.trace].Nodup ∧
  registration.scope.aqueousStockSupport ≠ registration.scope.gasStockSupport ∧ 0 < registration.molarMass ∧
  0 ≤ registration.limits.absoluteBalance ∧ 0 ≤ registration.limits.discharged ∧ 0 ≤ registration.limits.vented ∧
  (registration.lanes.values.map Support.port).Nodup ∧ (registration.lanes.values.map Support.throughput).Nodup ∧
  (registration.lanes.values.map Support.composition).Nodup ∧
  trace.scope = registration.scope ∧ trace.window = registration.window ∧
  trace.model = selected.originals.model ∧ trace.calibration = selected.originals.calibration ∧
  trace.lanes.values.map Lane.support = registration.lanes.values ∧
  trace.lanes.feed.measurement.Admitted false ∧ trace.lanes.discharged.measurement.Admitted false ∧
  trace.lanes.vented.measurement.Admitted true ∧ trace.lanes.recovered.measurement.Admitted true

instance (selected : Selection) (registration : Registration) (trace : Trace) :
    Decidable (Admitted selected registration trace) := by
  unfold Admitted
  infer_instance

def project (selected : Selection) (registration : Registration) (trace : Trace) : Result :=
  let loads : Lanes Band := ⟨trace.lanes.feed.measurement.load 1, trace.lanes.discharged.measurement.load 1,
    trace.lanes.vented.measurement.load registration.molarMass, trace.lanes.recovered.measurement.load registration.molarMass⟩
  let difference := residual trace.opening trace.closing loads
  let balance := decideTolerance difference registration.limits.absoluteBalance
  let discharged := decideMaximum loads.discharged registration.limits.discharged
  let vented := decideMaximum loads.vented registration.limits.vented
  ⟨selected.registration, selected.originals, registration.scope, registration.window, loads,
    ⟨registration.lanes.discharged, trace.lanes.discharged.measurement.carrier, loads.discharged⟩,
    difference, registration.limits, balance, discharged, vented, combineDecisions [balance, discharged, vented]⟩

structure Documents where
  registration : List UInt8
  trace : List UInt8
  result : List UInt8

structure Checked (selected : Selection) (documents : Documents) where
  registration : Registration
  trace : Trace
  result : Result
  originalRegistration : decodeBytes decodeRegistration documents.registration wireLimits = some registration
  originalTrace : decodeBytes decodeTrace documents.trace wireLimits = some trace
  originalResult : decodeBytes decodeResult documents.result wireLimits = some result
  admitted : Admitted selected registration trace
  exactResult : result = project selected registration trace

private def decoded? (decoder : Value → Option α) (bytes : List UInt8) :
    Option { value // decodeBytes decoder bytes wireLimits = some value } :=
  (decodeBytes decoder bytes wireLimits).attach

private theorem decoded_eq_some {decoder : Value → Option α} {bytes value}
    (exact : decodeBytes decoder bytes wireLimits = some value) :
    decoded? decoder bytes = some ⟨value, exact⟩ :=
  Option.attach_eq_some_iff.mpr exact

def replay (selected : Selection) (documents : Documents) : Option (Checked selected documents) := do
  let registration ← decoded? decodeRegistration documents.registration
  let trace ← decoded? decodeTrace documents.trace
  let result ← decoded? decodeResult documents.result
  if consistent : Admitted selected registration.val trace.val ∧
      result.val = project selected registration.val trace.val then
    some ⟨registration.val, trace.val, result.val, registration.property, trace.property,
      result.property, consistent.1, consistent.2⟩
  else none

/-- Independently checked original byte decodings compose with the registered report. -/
theorem replay_eq_some {selected documents} (checked : Checked selected documents) :
    replay selected documents = some checked := by
  obtain ⟨_, _, _, reg, trace, result, admitted, exact⟩ := checked
  simp only [replay, decoded_eq_some reg, decoded_eq_some trace, decoded_eq_some result,
    Bind.bind, Option.bind_some, dif_pos (And.intro admitted exact)]

/-- A receiver may consume this exact discharge projection after independently
matching its support. Vent and recovery are distinct registered routes. -/
theorem receiver_projection_on_discharge {selected documents} (checked : Checked selected documents) :
    checked.result.receiver.support = checked.registration.lanes.discharged ∧
    checked.result.receiver.volume = checked.trace.lanes.discharged.measurement.carrier ∧
    checked.result.receiver.load = checked.result.loads.discharged := by
  rw [checked.exactResult]
  exact ⟨rfl, rfl, rfl⟩

theorem replay_refuses_unadmitted_trace {selected documents registration trace result}
    (reg : decodeBytes decodeRegistration documents.registration wireLimits = some registration)
    (measurement : decodeBytes decodeTrace documents.trace wireLimits = some trace)
    (output : decodeBytes decodeResult documents.result wireLimits = some result)
    (invalid : ¬ Admitted selected registration trace) :
    replay selected documents = none := by
  have refused : ¬ (Admitted selected registration trace ∧ result = project selected registration trace) :=
    fun accepted => invalid accepted.1
  simp only [replay, decoded_eq_some reg, decoded_eq_some measurement, decoded_eq_some output,
    Bind.bind, Option.bind_some, dif_neg refused]

end GeoLean.Oil.R04.ProducedWaterCarbonSource

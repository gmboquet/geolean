/-
Copyright (c) 2026 SciCert contributors. Released under the MIT license in LICENSE.
The nominal stock replay follows SciCert.Carbon.StockBalanceSource.
-/
import GeoLean.Coupling.WaterCarbonFeedbackRuns
import Mathlib.Data.Rat.Cast.Order

/-! Nominal stock targets for the registered baseline. Reconstruct the signed
transfer and directional amounts from the four original files using the
stock wire contract. Signature validity and geometric support come from the
host-approved receiver and candidate. -/
namespace GeoLean.Coupling.WaterCarbonFeedbackLedger

open GeoLean.Coupling.WaterCarbonFeedbackOriginals (Original)
open GeoLean.Coupling.WaterCarbonFeedbackRuns (Point Registered)
open GeoLean.Wire

private abbrev Object := List (String × Value)
private abbrev Band := ℚ × ℚ

private def text? : Value → Option String
  | .string value => some value
  | _ => none

private def integer? : Value → Option Int
  | .integer value => some value
  | _ => none

private def object? : Value → Option Object
  | .object fields => some fields
  | _ => none

private def flexible? (required optional : List String) (value : Value) : Option Object := do
  let fields ← object? value
  let extras := optional.filter (fun name => (Fields.field? fields name).isSome)
  Fields.object? (required ++ extras) value

private def q? := Fields.rational? 96

private def band? : Value → Option Band
  | .array [start, stop] => do
    return (← q? start, ← q? stop)
  | _ => none

private def unit? (expected : List Int) (value : Value) : Option Unit := do
  let observed ← Fields.array? integer? value
  guard (observed = expected)

private def qField? (fields : Object) (name : String) (expected : ℚ) : Option Unit := do
  let recorded ← Fields.field? fields name >>= q?
  guard (recorded = expected)

private def label? (value : Value) : Option String := do
  let label ← text? value
  guard (label ≠ "")
  return label

private def rateRow? (value : Value) : Option (String × ℚ) := do
  let fields ← Fields.object? ["cell", "value"] value
  let name ← Fields.field? fields "cell" >>= label?
  let rate ← Fields.field? fields "value" >>= q?
  return (name, rate)

private structure Cell where
  name : String
  start : ℚ
  stop : ℚ
  discharge : ℚ
  concentration : ℚ

private def duration (cell : Cell) : ℚ := cell.stop - cell.start

private def cumulativeAt (cells : List Cell) (stop : ℚ) : Option (ℚ × ℚ) := do
  let rows ← cells.mapM fun cell =>
    if cell.stop ≤ stop then
      let volume := duration cell * cell.discharge
      some (volume, volume * cell.concentration)
    else if stop ≤ cell.start then some (0, 0)
    else none
  return rows.foldl (fun sum row => (sum.1 + row.1, sum.2 + row.2)) (0, 0)

def stockEnding (initial lateral nonlateral : ℚ) : ℚ :=
  initial + (lateral + nonlateral)

theorem stockEnding_identity (initial lateral imports exports : ℚ) :
    stockEnding initial lateral (imports - exports) = initial + (lateral + (imports - exports)) := rfl

private def timeUnit : List Int := [0, 0, 1, 0, 0, 0, 0]
private def carbonTimeUnit : List Int := [-3, 1, 1, 0, 0, 0, 0]
private def rateUnit : List Int := [3, 0, -1, 0, 0, 0, 0]
private def massFunctional : String := "lateral-carbon-mass"

private def weights? (roster : Object) (name : String) (cells : List Cell)
    (stop : ℚ) (carbon : Bool) : Option Unit := do
  let row ← Fields.field? roster name >>=
    Fields.object? ["coefficients", "coefficient_unit", "maximum_absolute_error"]
  Fields.field? row "coefficient_unit" >>= unit? (if carbon then carbonTimeUnit else timeUnit)
  let coefficients ← Fields.field? row "coefficients" >>= Fields.object? (cells.map Cell.name)
  let _ ← cells.mapM fun cell =>
    let weight := if cell.stop ≤ stop then
      duration cell * (if carbon then cell.concentration else 1)
    else 0
    qField? coefficients cell.name weight
  return ()

structure Amount where
  magnitude : ℚ
  amplitudes : List ℚ
  deriving DecidableEq

private def amount? (fields : Object) (channels : List String) : Option Amount := do
  let magnitude ← Fields.field? fields "magnitude_kg_c" >>= q?
  let amplitudes ← Fields.field? fields "shared_error_amplitudes_kg_c" >>= object?
  guard (amplitudes.all fun pair => channels.contains pair.1)
  let readings ← channels.mapM fun name =>
    match Fields.field? amplitudes name with
    | none => some 0
    | some value => q? value
  guard ((readings.map abs).sum ≤ magnitude)
  return ⟨magnitude, readings⟩

structure Path where
  name : String
  counterparty : String
  inward : Bool
  total : Amount

private def path? (compartment name : String) (channels : List String) (value : Value) : Option Path := do
  let fields ← Fields.object? ["counterparty", "direction", "magnitude_kg_c",
    "shared_error_amplitudes_kg_c"] value
  let counterparty ← Fields.field? fields "counterparty" >>= label?
  let direction ← Fields.field? fields "direction" >>= text?
  guard (counterparty ≠ compartment ∧ counterparty ≠ "lateral-water-remap" ∧
    (direction = "in" ∨ direction = "out"))
  return ⟨name, counterparty, direction == "in", ← amount? fields channels⟩

private def net (paths : List Path) (amounts : List Amount) : ℚ :=
  (List.zipWith (fun path amount => if path.inward then amount.magnitude else -amount.magnitude)
    paths amounts).sum

private def addAmount (left right : Amount) : Amount :=
  ⟨left.magnitude + right.magnitude, List.zipWith (· + ·) left.amplitudes right.amplitudes⟩

structure Checkpoint where
  stop : ℚ
  water : String
  carbon : String
  volume : ℚ
  mass : ℚ
  nonlateral : ℚ
  amounts : List Amount

structure Balance where
  window : Band
  datum : String
  channels : List String
  paths : List Path
  initial : ℚ
  volume : ℚ
  mass : ℚ
  nonlateral : ℚ
  checkpoints : List Checkpoint

private def schedule? (finish initial : ℚ) (cells : List Cell) (paths : List Path)
    (channels : List String) (weighted : Object) :
    ℚ → List Amount → List Value → List Value → Option (List Checkpoint)
  | previous, totals, [], [] => do
    guard (previous = finish ∧ totals = paths.map Path.total)
    return []
  | previous, totals, period :: rest, entry :: outputs => do
    let fields ← Fields.object? ["end_time_seconds", "water_functional", "carbon_functional",
      "gross_nonlateral_fluxes"] period
    let stop ← Fields.field? fields "end_time_seconds" >>= q?
    guard (previous < stop ∧ stop ≤ finish)
    let water ← Fields.field? fields "water_functional" >>= label?
    let carbon ← Fields.field? fields "carbon_functional" >>= label?
    let limits ← Fields.field? fields "gross_nonlateral_fluxes" >>= Fields.object? (paths.map Path.name)
    let amounts ← paths.mapM fun path => do
      let row ← Fields.field? limits path.name >>= Fields.object? ["magnitude_kg_c", "shared_error_amplitudes_kg_c"]
      amount? row channels
    let next := List.zipWith addAmount totals amounts
    let (volume, mass) ← cumulativeAt cells stop
    weights? weighted water cells stop false
    weights? weighted carbon cells stop true
    let result ← Fields.object? ["end_time_seconds", "cumulative_water_volume_m3", "cumulative_lateral_carbon_kg_c",
      "cumulative_nonlateral_net_kg_c", "ending_stock_kg_c"] entry
    qField? result "end_time_seconds" stop
    qField? result "cumulative_water_volume_m3" volume
    qField? result "cumulative_lateral_carbon_kg_c" mass
    let other := net paths next
    qField? result "cumulative_nonlateral_net_kg_c" other
    qField? result "ending_stock_kg_c" (stockEnding initial mass other)
    let tail ← schedule? finish initial cells paths channels weighted stop next rest outputs
    return ⟨stop, water, carbon, volume, mass, other, next⟩ :: tail
  | _, _, _, _ => none

/-- Recompute and check signed cell integration, directional amounts and every
recorded stock row, retaining the verified operands for uncertainty propagation. -/
def evaluateBalance (registration candidate configuration output : List UInt8)
    (limits : Limits) (registrationPin candidatePin configurationPin : String) :
    Option Balance := do
  let receiver ← Fields.decodeBytes (flexible?
    ["format", "candidate", "destination_grid", "target_support", "quantity", "representation", "unit", "frame",
      "time_datum", "window", "target", "linear_functional", "functional_target_supports", "alternative_source_fields",
      "source_mean_error_basis"] ["surrogate_witness", "alternative_surrogate_witnesses", "weighted_functionals"])
    registration limits
  Fields.field? receiver "format" >>= Fields.literal? "scicert-water-carbon-receiver-input/2"
  Fields.field? receiver "candidate" >>= Fields.literal? candidatePin
  Fields.field? receiver "quantity" >>= Fields.literal? "lateral-water-discharge"
  Fields.field? receiver "representation" >>= Fields.literal? "time-mean-extensive-amount"
  Fields.field? receiver "unit" >>= unit? rateUnit
  let clock ← Fields.field? receiver "time_datum" >>= label?
  let grid ← Fields.field? receiver "destination_grid" >>= label?
  let window ← Fields.field? receiver "window" >>= band?
  guard (window.1 < window.2)
  let target ← Fields.decodeBytes (Fields.object? ["format", "destination_grid", "source_field", "rows", "quantity",
    "representation", "unit", "window"]) candidate limits
  Fields.field? target "format" >>= Fields.literal? "scicert-spacetime-cell-candidate/1"
  Fields.field? target "destination_grid" >>= Fields.literal? grid
  Fields.field? target "quantity" >>= Fields.literal? "lateral-water-discharge"
  Fields.field? target "representation" >>= Fields.literal? "time-mean-extensive-amount"
  Fields.field? target "unit" >>= unit? rateUnit
  let targetWindow ← Fields.field? target "window" >>= band?
  guard (targetWindow = window)
  let rates ← Fields.field? target "rows" >>= Fields.array? rateRow?
  guard (rates.length ≤ 1024 ∧ (rates.map Prod.fst).Nodup)

  let settings ← Fields.decodeBytes object? configuration limits
  let mode ← Fields.field? settings "format" >>= text?
  let gross := mode == "scicert-water-carbon-stock-configuration/3"
  let byCell := gross || mode == "scicert-water-carbon-stock-configuration/2"
  guard (byCell || mode == "scicert-water-carbon-stock-configuration/1")
  let scheduled := (Fields.field? settings "balance_schedule").isSome
  guard (!scheduled || gross)
  let concentrationKey := if byCell then "dissolved_carbon_concentrations_kg_c_m3"
    else "dissolved_carbon_concentration_kg_c_m3"
  let exchangeKey := if gross then "gross_nonlateral_fluxes" else "other_net_exchange_kg_c"
  let settings ← Fields.object? (["format", "compartment", "receiving_cells", "receiver_input_sha256", "time_datum",
    "window", "initial_stock_kg_c", concentrationKey, exchangeKey] ++
    (if scheduled then ["balance_schedule"] else [])) (.object settings)
  Fields.field? settings "receiver_input_sha256" >>= Fields.literal? registrationPin
  Fields.field? settings "time_datum" >>= Fields.literal? clock
  let configWindow ← Fields.field? settings "window" >>= band?
  guard (configWindow = window)
  let compartment ← Fields.field? settings "compartment" >>= label?
  let names ← Fields.field? settings "receiving_cells" >>= Fields.array? label?
  guard (0 < names.length ∧ names.length ≤ 1024 ∧ names.Nodup)
  if byCell then
    guard (List.Perm (rates.map Prod.fst) names)
  let initial ← Fields.field? settings "initial_stock_kg_c" >>= q?
  guard (0 ≤ initial)

  let support ← Fields.field? receiver "functional_target_supports" >>= Fields.object? names
  let functional ← Fields.field? receiver "linear_functional" >>=
    Fields.object? ["coefficients", "maximum_absolute_error", "source_mean_errors"]
  let coefficients ← Fields.field? functional "coefficients" >>= object?
  let extras ← (coefficients.filter fun row => !(names.contains row.1)).mapM fun row => q? row.2
  guard (extras.all (· == 0))
  let errors ← Fields.field? functional "source_mean_errors" >>= object?
  let channels := errors.map Prod.fst
  guard (channels.length ≤ 256)
  let concentration ← Fields.field? settings concentrationKey
  let concentrations ← if byCell then Fields.object? names concentration else pure []
  let cells ← names.mapM fun name => do
    let time ← Fields.field? support name >>= Fields.object? ["time_interval", "area_time"]
    let (start, stop) ← Fields.field? time "time_interval" >>= band?
    let areaTime ← Fields.field? time "area_time" >>= q?
    let value ← if byCell then Fields.field? concentrations name >>= q? else q? concentration
    guard (window.1 ≤ start ∧ start < stop ∧ stop ≤ window.2 ∧ 0 < areaTime ∧ 0 ≤ value)
    qField? coefficients name ((stop - start) / (window.2 - window.1))
    let rate ← rates.lookup name
    return Cell.mk name start stop rate value
  let weighted ←
    match Fields.field? receiver "weighted_functionals" with
    | some value => object? value
    | none => pure []
  if byCell then
    weights? weighted massFunctional cells window.2 true
  else
    guard ((Fields.field? weighted massFunctional).isNone)
  let (volume, mass) ← cumulativeAt cells window.2
  let paths ← if gross then do
    let entries ← Fields.field? settings exchangeKey >>= object?
    guard (0 < entries.length ∧ entries.length ≤ 256 ∧ massFunctional ∉ entries.map Prod.fst)
    entries.mapM fun row => path? compartment row.1 channels row.2
  else pure []
  let other ← if gross then pure (net paths (paths.map Path.total)) else
    Fields.field? settings exchangeKey >>= q?

  let recorded ← Fields.decodeBytes (Fields.object?
    (["format", "configuration_sha256", "receiver_input_sha256", "candidate_sha256", "lateral_water_volume_m3",
      "lateral_carbon_mass_kg_c", "stock_change_kg_c", "ending_stock_kg_c"] ++
     (if gross then ["gross_nonlateral_fluxes_kg_c"] else []) ++
     (if scheduled then ["balance_schedule"] else []))) output limits
  let outputFormat := if scheduled then "scicert-water-carbon-stock-output/3"
    else if gross then "scicert-water-carbon-stock-output/2" else "scicert-water-carbon-stock-output/1"
  Fields.field? recorded "format" >>= Fields.literal? outputFormat
  Fields.field? recorded "configuration_sha256" >>= Fields.literal? configurationPin
  Fields.field? recorded "receiver_input_sha256" >>= Fields.literal? registrationPin
  Fields.field? recorded "candidate_sha256" >>= Fields.literal? candidatePin
  qField? recorded "lateral_water_volume_m3" volume
  qField? recorded "lateral_carbon_mass_kg_c" mass
  qField? recorded "stock_change_kg_c" (mass + other)
  qField? recorded "ending_stock_kg_c" (stockEnding initial mass other)
  if gross then
    let amounts ← Fields.field? recorded "gross_nonlateral_fluxes_kg_c" >>= Fields.object? (paths.map Path.name)
    let _ ← paths.mapM fun path => qField? amounts path.name path.total.magnitude
    pure ()
  let checkpoints ← if scheduled then do
    let periods ← Fields.field? settings "balance_schedule" >>= Fields.array? some
    let outputs ← Fields.field? recorded "balance_schedule" >>= Fields.array? some
    guard (2 ≤ periods.length ∧ periods.length ≤ 256)
    let empty := paths.map (fun _ => Amount.mk 0 (channels.map fun _ => 0))
    schedule? window.2 initial cells paths channels weighted window.1 empty periods outputs
  else pure []
  return ⟨window, clock, channels, paths, initial, volume, mass, other, checkpoints⟩

structure Target where
  waterVolume : ℚ
  carbonStock : ℚ
  deriving DecidableEq, Repr

def Target.state (target : Target) (waterOpening : ℚ) : Point :=
  (waterOpening + target.waterVolume, target.carbonStock)

structure DatedTarget where
  time : ℚ
  target : Target
  deriving DecidableEq, Repr

structure Targets where
  horizon : Target
  dated : List DatedTarget
  deriving DecidableEq, Repr

def stockTargets (balance : Balance) : Targets :=
  ⟨⟨balance.volume, stockEnding balance.initial balance.mass balance.nonlateral⟩,
    balance.checkpoints.map fun row =>
      ⟨row.stop, ⟨row.volume, stockEnding balance.initial row.mass row.nonlateral⟩⟩⟩

structure Originals where
  receiver : Original
  candidate : Original
  output : Original

structure Pins where
  candidate : String
  output : String

private def Originals.pins (sources : Originals) : List String :=
  [sources.receiver.measuredDigest, sources.candidate.measuredDigest, sources.output.measuredDigest]

structure Checked {water carbon original} (registered : Registered water carbon original)
    (sources : Originals) (pins : Pins) where
  balance : Balance
  originals : sources.pins = [water.selected.receiver, pins.candidate, pins.output]
  exact : evaluateBalance sources.receiver.bytes sources.candidate.bytes water.configuration.bytes
    sources.output.bytes water.limits water.selected.receiver pins.candidate water.selected.configuration = some balance
  baseline : balance.window = (registered.run .baseline).horizon ∧
    balance.datum = registered.waterDynamics.datum ∧ balance.initial = (registered.run .baseline).opening.2
  scheduleTolerance : balance.checkpoints.isEmpty || water.model.operands.balanceTolerance.isSome

inductive Failure where
  | identityMismatch | ledgerRejected | baselineMismatch | missingBalanceTolerance
  deriving DecidableEq, Repr

/-- Read the exact configuration already bound to the baseline. The caller
supplies the independently approved candidate and stock output pins. -/
def check {water carbon original} (registered : Registered water carbon original)
    (sources : Originals) (pins : Pins) : Except Failure (Checked registered sources pins) :=
  if selected : sources.pins = [water.selected.receiver, pins.candidate, pins.output] ∧
      ([water.selected.configuration] ++ sources.pins).Nodup ∧
      ([water.selected.configuration] ++ sources.pins).all Graph.digestSyntax = true then
    match verified : evaluateBalance sources.receiver.bytes sources.candidate.bytes water.configuration.bytes
      sources.output.bytes water.limits water.selected.receiver pins.candidate water.selected.configuration with
    | none => .error .ledgerRejected
    | some balance =>
      if baseline : balance.window = (registered.run .baseline).horizon ∧
          balance.datum = registered.waterDynamics.datum ∧ balance.initial = (registered.run .baseline).opening.2 then
        if schedule : balance.checkpoints.isEmpty || water.model.operands.balanceTolerance.isSome then
          .ok ⟨balance, selected.1, verified, baseline, schedule⟩
        else .error .missingBalanceTolerance
      else .error .baselineMismatch
  else .error .identityMismatch

def Checked.targets {water carbon original} {registered : Registered water carbon original}
    {sources pins} (verified : Checked registered sources pins) : Targets :=
  stockTargets verified.balance

theorem Checked.original_targets {water carbon original} {registered : Registered water carbon original}
    {sources pins} (verified : Checked registered sources pins) :
    ∃ balance, evaluateBalance sources.receiver.bytes sources.candidate.bytes water.configuration.bytes
      sources.output.bytes water.limits water.selected.receiver pins.candidate water.selected.configuration =
        some balance ∧ stockTargets balance = verified.targets :=
  ⟨verified.balance, verified.exact, rfl⟩

theorem Checked.horizon_target {water carbon original} {registered : Registered water carbon original}
    {sources pins} (verified : Checked registered sources pins) :
    let opening := (registered.run .baseline).opening
    verified.targets.horizon.state opening.1 =
      (opening.1 + verified.balance.volume, opening.2 + verified.balance.mass + verified.balance.nonlateral) := by
  simp only [targets, stockTargets, Target.state, stockEnding, verified.baseline.2.2, add_assoc]

end GeoLean.Coupling.WaterCarbonFeedbackLedger

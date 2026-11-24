import GeoLean.Coupling.WaterCarbonReceiverRates

/-! Reconstruct the original scheduled stock candidate amounts from whole
receiver cells admitted by the measured clock and receiver rate proof. -/
namespace GeoLean.Coupling.WaterCarbonStockCheckpoints

open GeoLean.Coupling.WaterCarbonDonorRates (CellSupport integer? period? text?)
open GeoLean.Coupling.WaterCarbonReceiverRates (Rates table? Reconstruction)
open GeoLean.Coupling.WaterCarbonSlabWeights (Selection TimeIndexedSelection)
open GeoLean.General (SourceIndex)
open GeoLean.Wire GeoLean.Wire.Fields

structure StockSelection where
  configuration : SourceIndex
  output : SourceIndex

structure CutRequest where
  stop : ℚ
  waterFunctional : String

structure Configuration where
  receivingCells : List String
  schedule : List CutRequest

structure OutputRow where
  stop : ℚ
  amount : ℚ

structure Output where
  horizon : ℚ
  schedule : List OutputRow

private def request? (bits : Nat) (value : Value) : Option CutRequest := do
  let fields ← object? ["end_time_seconds", "water_functional", "carbon_functional", "gross_nonlateral_fluxes"] value
  let name ← field? fields "water_functional" >>= text?
  guard (!name.isEmpty)
  return ⟨← field? fields "end_time_seconds" >>= rational? bits, name⟩

def decodeConfiguration (bits : Nat) (clock : Selection) (value : Value) : Option Configuration := do
  let fields ← object? ["format", "compartment", "receiving_cells", "receiver_input_sha256", "time_datum",
    "window", "dissolved_carbon_concentrations_kg_c_m3", "initial_stock_kg_c", "gross_nonlateral_fluxes",
    "balance_schedule"] value
  literal? "scicert-water-carbon-stock-configuration/3" (← field? fields "format")
  literal? clock.support.receiverDeclaration.digest (← field? fields "receiver_input_sha256")
  literal? clock.timeDatum (← field? fields "time_datum")
  let (opening, closing) ← field? fields "window" >>= period? bits
  guard (clock.knots.head? = some opening ∧ clock.knots.getLast? = some closing)
  return ⟨← field? fields "receiving_cells" >>= array? text?,
    ← field? fields "balance_schedule" >>= array? (request? bits)⟩

private def outputRow? (inputBits arithmeticBits : Nat) (value : Value) : Option OutputRow := do
  let fields ← object? ["end_time_seconds", "cumulative_water_volume_m3", "cumulative_lateral_carbon_kg_c",
    "cumulative_nonlateral_net_kg_c", "ending_stock_kg_c"] value
  return ⟨← field? fields "end_time_seconds" >>= rational? inputBits,
    ← field? fields "cumulative_water_volume_m3" >>= rational? arithmeticBits⟩

def decodeOutput (inputBits arithmeticBits : Nat) (clock : Selection)
    (candidate : SourceIndex) (stock : StockSelection) (value : Value) : Option Output := do
  let fields ← object? ["format", "configuration_sha256", "receiver_input_sha256", "candidate_sha256",
    "lateral_water_volume_m3", "lateral_carbon_mass_kg_c", "stock_change_kg_c", "ending_stock_kg_c",
    "gross_nonlateral_fluxes_kg_c", "balance_schedule"] value
  literal? "scicert-water-carbon-stock-output/3" (← field? fields "format")
  literal? stock.configuration.digest (← field? fields "configuration_sha256")
  literal? clock.support.receiverDeclaration.digest (← field? fields "receiver_input_sha256")
  literal? candidate.digest (← field? fields "candidate_sha256")
  return ⟨← field? fields "lateral_water_volume_m3" >>= rational? arithmeticBits,
    ← field? fields "balance_schedule" >>= array? (outputRow? inputBits arithmeticBits)⟩

private def waterCoefficients? (bits : Nat) (entries : List (String × Value)) (name : String) : Option Rates := do
  let fields ← field? entries name >>= object? ["coefficients", "coefficient_unit", "maximum_absolute_error"]
  let units ← field? fields "coefficient_unit" >>= array? integer?
  let tolerance ← field? fields "maximum_absolute_error" >>= rational? bits
  guard (units = [0, 0, 1, 0, 0, 0, 0] ∧ 0 ≤ tolerance)
  field? fields "coefficients" >>= table? bits

structure Checkpoint where
  stop : ℚ
  slabPrefixCount : Nat
  waterFunctional : String
  closedCells : List String
  amount : ℚ

private def resolveCheckpoint? (bits : Nat) (clock : Selection) (functions : List (String × Value))
    (receiver : Reconstruction) (request : CutRequest) (output : OutputRow) : Option Checkpoint := do
  guard (request.stop = output.stop)
  let (_, index) ← clock.knots.zipIdx.find? (fun row => row.1 == request.stop)
  guard (∀ row ∈ receiver.support, row.stop ≤ request.stop ∨ request.stop ≤ row.start)
  let closed := receiver.support.filter (fun row => decide (row.stop ≤ request.stop))
  let declared ← waterCoefficients? bits functions request.waterFunctional
  let coefficients := receiver.support.map fun row =>
    (row.cell, if row.stop ≤ request.stop then row.activeDuration else 0)
  guard (declared.Perm coefficients)
  let amounts ← closed.mapM fun row => receiver.amounts.lookup row.cell
  guard (output.amount = amounts.sum)
  return ⟨request.stop, index, request.waterFunctional, closed.map CellSupport.cell, amounts.sum⟩

def reconstruct (bits : Nat) (clock : Selection) (receiver : Reconstruction) (functions : Value)
    (configuration : Configuration) (output : Output) : Option (List Checkpoint) := do
  guard (configuration.receivingCells.Perm (receiver.support.map CellSupport.cell))
  guard (2 ≤ configuration.schedule.length ∧ configuration.schedule.length = output.schedule.length)
  let opening ← clock.knots.head?
  let closing ← clock.knots.getLast?
  let stops := configuration.schedule.map CutRequest.stop
  guard (stops.getLast? = some closing)
  guard (((opening :: stops).zip stops).all (fun row => decide (row.1 < row.2)))
  let .object entries := functions | none
  guard ((entries.map Prod.fst).Nodup)
  let checkpoints ← (configuration.schedule.zip output.schedule).mapM fun (request, observed) =>
    resolveCheckpoint? bits clock entries receiver request observed
  let last ← checkpoints.getLast?
  guard (last.amount = output.horizon ∧ output.horizon = receiver.horizon)
  return checkpoints

structure Checked (limits : Limits) (inputBits arithmeticBits : Nat) (clock : Selection)
    (candidate : SourceIndex) (stock : StockSelection) (configurationRaw outputRaw : List UInt8)
    (receiver : Reconstruction) (functions : Value) where
  configuration : Configuration
  output : Output
  checkpoints : List Checkpoint
  configurationDecoded : decodeBytes (decodeConfiguration inputBits clock) configurationRaw limits =
    some configuration
  outputDecoded : decodeBytes (decodeOutput inputBits arithmeticBits clock candidate stock) outputRaw limits = some output
  reconstructed : reconstruct inputBits clock receiver functions configuration output = some checkpoints

def check (limits : Limits) (inputBits arithmeticBits : Nat) (clock : Selection)
    (candidate : SourceIndex) (stock : StockSelection) (configurationRaw outputRaw : List UInt8)
    (receiver : Reconstruction) (functions : Value) :
    Option (Checked limits inputBits arithmeticBits clock candidate stock configurationRaw outputRaw receiver functions) :=
  if configurationRaw.length = stock.configuration.bytes ∧ outputRaw.length = stock.output.bytes then
    match config : decodeBytes (decodeConfiguration inputBits clock) configurationRaw limits,
      observed : decodeBytes (decodeOutput inputBits arithmeticBits clock candidate stock) outputRaw limits with
    | some configuration, some output =>
      match derived : reconstruct inputBits clock receiver functions configuration output with
      | some checkpoints => some ⟨configuration, output, checkpoints, config, observed, derived⟩
      | none => none
    | _, _ => none
  else none

structure CheckedInput {gl : Limits} {gb : Nat} {selected : TimeIndexedSelection}
    {geometryRaw : List UInt8} {dl : Limits} {dib dab : Nat} {fieldRaw donorReference : List UInt8}
    {rl : Limits} {rib rab : Nat} {candidate : SourceIndex} {registrationRaw candidateRaw receiverReference : List UInt8}
    (limits : Limits) (inputBits arithmeticBits : Nat) (stock : StockSelection) (configurationRaw outputRaw : List UInt8) where
  receiver : WaterCarbonReceiverRates.CheckedInput gl gb selected geometryRaw dl dib dab fieldRaw donorReference
    rl rib rab candidate registrationRaw candidateRaw receiverReference
  functions : Value
  registeredFunctions : receiver.receiver.registered.weightedFunctionals = some functions
  stockResult : Checked limits inputBits arithmeticBits selected.clock candidate stock configurationRaw outputRaw
    receiver.receiver.result functions

def checkWithReceiver {gl gb selected geometryRaw dl dib dab fieldRaw donorReference
    rl rib rab candidate registrationRaw candidateRaw receiverReference}
    (receiverResult : Option (WaterCarbonReceiverRates.CheckedInput gl gb selected geometryRaw dl dib dab
      fieldRaw donorReference rl rib rab candidate registrationRaw candidateRaw receiverReference))
    (limits : Limits) (inputBits arithmeticBits : Nat) (stock : StockSelection) (configurationRaw outputRaw : List UInt8) :
    Option (CheckedInput (gl := gl) (gb := gb) (selected := selected) (geometryRaw := geometryRaw)
      (dl := dl) (dib := dib) (dab := dab) (fieldRaw := fieldRaw) (donorReference := donorReference)
      (rl := rl) (rib := rib) (rab := rab) (candidate := candidate) (registrationRaw := registrationRaw)
      (candidateRaw := candidateRaw) (receiverReference := receiverReference)
      limits inputBits arithmeticBits stock configurationRaw outputRaw) := do
  let receiver ← receiverResult
  match registered : receiver.receiver.registered.weightedFunctionals with
  | some functions =>
    (check limits inputBits arithmeticBits selected.clock candidate stock configurationRaw outputRaw
      receiver.receiver.result functions).map fun result => ⟨receiver, functions, registered, result⟩
  | none => none

theorem Checked.original_configuration {limits ib ab clock candidate stock cr oraw receiver functions}
    (result : Checked limits ib ab clock candidate stock cr oraw receiver functions) :
    ∃ value, Grammar.ByteDocument cr value ∧ Grammar.Admissible limits cr value ∧
      decodeConfiguration ib clock value = some result.configuration :=
  decodeBytes_sound result.configurationDecoded

theorem Checked.original_output {limits ib ab clock candidate stock cr oraw receiver functions}
    (result : Checked limits ib ab clock candidate stock cr oraw receiver functions) :
    ∃ value, Grammar.ByteDocument oraw value ∧ Grammar.Admissible limits oraw value ∧
      decodeOutput ib ab clock candidate stock value = some result.output :=
  decodeBytes_sound result.outputDecoded

theorem Checked.checkpoint_correspondence {limits ib ab clock candidate stock cr oraw receiver functions}
    (result : Checked limits ib ab clock candidate stock cr oraw receiver functions) :
    reconstruct ib clock receiver functions result.configuration result.output = some result.checkpoints :=
  result.reconstructed

#print axioms Checked.original_configuration
#print axioms Checked.original_output
#print axioms Checked.checkpoint_correspondence

end GeoLean.Coupling.WaterCarbonStockCheckpoints

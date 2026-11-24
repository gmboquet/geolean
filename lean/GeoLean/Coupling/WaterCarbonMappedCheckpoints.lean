import GeoLean.Coupling.WaterCarbonStockCheckpoints

/-! Compare a retained nominal report with the signed whole-cell stock
amounts and the checked time-indexed donor remap at every selected cut. -/
namespace GeoLean.Coupling.WaterCarbonMappedCheckpoints

open GeoLean.Coupling.WaterCarbonDonorRates (text?)
open GeoLean.Coupling.WaterCarbonSignedPrefix (Slab mappedPrefix donorPrefix)
open GeoLean.Coupling.WaterCarbonSlabWeights (TimeIndexedSelection)
open GeoLean.Coupling.WaterCarbonStockCheckpoints (Checkpoint StockSelection)
open GeoLean.General (SourceIndex)
open GeoLean.Wire GeoLean.Wire.Fields

structure Amounts where
  candidate : ℚ
  mapped : ℚ
  residual : ℚ
  deriving DecidableEq

structure CheckpointRow where
  stop : ℚ
  waterFunctional : String
  amounts : Amounts
  deriving DecidableEq

structure Projection where
  horizon : Amounts
  checkpoints : List CheckpointRow
  deriving DecidableEq

def Projection.conserved (projection : Projection) : Bool :=
  projection.horizon.residual == 0 &&
    projection.checkpoints.all (fun row => row.amounts.residual == 0)

private def amountKeys := ["candidate_volume_m3", "mapped_nominal_volume_m3", "candidate_minus_mapped_m3"]

private def readAmounts? (bits : Nat) (fields : List (String × Value)) : Option Amounts := do
  return ⟨← field? fields "candidate_volume_m3" >>= rational? bits,
    ← field? fields "mapped_nominal_volume_m3" >>= rational? bits,
    ← field? fields "candidate_minus_mapped_m3" >>= rational? bits⟩

private def readCheckpoint? (inputBits arithmeticBits : Nat) (value : Value) : Option CheckpointRow := do
  let fields ← object? (["end_time_seconds", "water_functional"] ++ amountKeys) value
  return ⟨← field? fields "end_time_seconds" >>= rational? inputBits,
    ← field? fields "water_functional" >>= text?, ← readAmounts? arithmeticBits fields⟩

def decodeProjection (inputBits arithmeticBits : Nat) (value : Value) : Option Projection := do
  let fields ← object? ["format", "horizon", "checkpoints"] value
  literal? "scicert-native-water-carbon-lateral-volume/1" (← field? fields "format")
  return ⟨← field? fields "horizon" >>= object? amountKeys >>= readAmounts? arithmeticBits,
    ← field? fields "checkpoints" >>= array? (readCheckpoint? inputBits arithmeticBits)⟩

def signedAmounts (candidate mapped : ℚ) : Amounts :=
  ⟨candidate, mapped, candidate - mapped⟩

private def mapCheckpoint? (slabs : List Slab) (checkpoint : Checkpoint) : Option CheckpointRow :=
  if valid : checkpoint.slabPrefixCount < slabs.length + 1 then
    let mapped := mappedPrefix slabs ⟨checkpoint.slabPrefixCount, valid⟩
    some ⟨checkpoint.stop, checkpoint.waterFunctional, signedAmounts checkpoint.amount mapped⟩
  else none

def reconstruct (slabs : List Slab) (candidateHorizon : ℚ) (checkpoints : List Checkpoint) :
    Option Projection := do
  let horizon := signedAmounts candidateHorizon
    (mappedPrefix slabs ⟨slabs.length, Nat.lt_succ_self _⟩)
  let rows ← checkpoints.mapM (mapCheckpoint? slabs)
  let last ← rows.getLast?
  guard (last.amounts = horizon)
  return ⟨horizon, rows⟩

structure Checked (limits : Limits) (inputBits arithmeticBits : Nat) (native : SourceIndex)
    (raw : List UInt8) (slabs : List Slab) (candidateHorizon : ℚ) (checkpoints : List Checkpoint) where
  projection : Projection
  decoded : decodeBytes (decodeProjection inputBits arithmeticBits) raw limits = some projection
  reconstructed : reconstruct slabs candidateHorizon checkpoints = some projection

def check (limits : Limits) (inputBits arithmeticBits : Nat) (native : SourceIndex)
    (raw : List UInt8) (slabs : List Slab) (candidateHorizon : ℚ) (checkpoints : List Checkpoint) :
    Option (Checked limits inputBits arithmeticBits native raw slabs candidateHorizon checkpoints) :=
  if raw.length = native.bytes then
    match decoded : decodeBytes (decodeProjection inputBits arithmeticBits) raw limits with
    | none => none
    | some projection =>
      if reconstructed : reconstruct slabs candidateHorizon checkpoints = some projection then
        some ⟨projection, decoded, reconstructed⟩
      else none
  else none

structure CheckedInput {gl : Limits} {gb : Nat} {selected : TimeIndexedSelection}
    {geometryRaw : List UInt8} {dl : Limits} {dib dab : Nat} {fieldRaw donorReference : List UInt8}
    {rl : Limits} {rib rab : Nat} {candidate : SourceIndex}
    {registrationRaw candidateRaw receiverReference : List UInt8}
    {sl : Limits} {sib sab : Nat} {stock : StockSelection} {configurationRaw outputRaw : List UInt8}
    (limits : Limits) (inputBits arithmeticBits : Nat) (native : SourceIndex) (raw : List UInt8) where
  stockResult : WaterCarbonStockCheckpoints.CheckedInput
    (gl := gl) (gb := gb) (selected := selected) (geometryRaw := geometryRaw)
    (dl := dl) (dib := dib) (dab := dab) (fieldRaw := fieldRaw) (donorReference := donorReference)
    (rl := rl) (rib := rib) (rab := rab) (candidate := candidate) (registrationRaw := registrationRaw)
    (candidateRaw := candidateRaw) (receiverReference := receiverReference)
    sl sib sab stock configurationRaw outputRaw
  nominal : Checked limits inputBits arithmeticBits native raw stockResult.receiver.donor.donor.result.slabs
    stockResult.stockResult.output.horizon stockResult.stockResult.checkpoints

def checkWithStock {gl gb selected geometryRaw dl dib dab fieldRaw donorReference
    rl rib rab candidate registrationRaw candidateRaw receiverReference sl sib sab stock configurationRaw outputRaw}
    (stockResult : Option (WaterCarbonStockCheckpoints.CheckedInput
      (gl := gl) (gb := gb) (selected := selected) (geometryRaw := geometryRaw)
      (dl := dl) (dib := dib) (dab := dab) (fieldRaw := fieldRaw) (donorReference := donorReference)
      (rl := rl) (rib := rib) (rab := rab) (candidate := candidate) (registrationRaw := registrationRaw)
      (candidateRaw := candidateRaw) (receiverReference := receiverReference)
      sl sib sab stock configurationRaw outputRaw))
    (limits : Limits) (inputBits arithmeticBits : Nat) (native : SourceIndex) (raw : List UInt8) :
    Option (CheckedInput (gl := gl) (gb := gb) (selected := selected) (geometryRaw := geometryRaw)
      (dl := dl) (dib := dib) (dab := dab) (fieldRaw := fieldRaw) (donorReference := donorReference)
      (rl := rl) (rib := rib) (rab := rab) (candidate := candidate) (registrationRaw := registrationRaw)
      (candidateRaw := candidateRaw) (receiverReference := receiverReference)
      (sl := sl) (sib := sib) (sab := sab) (stock := stock) (configurationRaw := configurationRaw) (outputRaw := outputRaw)
      limits inputBits arithmeticBits native raw) := do
  let original ← stockResult
  let nominal ← check limits inputBits arithmeticBits native raw original.receiver.donor.donor.result.slabs
    original.stockResult.output.horizon original.stockResult.checkpoints
  return ⟨original, nominal⟩

theorem Checked.original_projection {limits ib ab native raw slabs candidateHorizon checkpoints}
    (result : Checked limits ib ab native raw slabs candidateHorizon checkpoints) :
    ∃ value, Grammar.ByteDocument raw value ∧ Grammar.Admissible limits raw value ∧
      decodeProjection ib ab value = some result.projection :=
  decodeBytes_sound result.decoded

theorem Checked.exact_comparison {limits ib ab native raw slabs candidateHorizon checkpoints}
    (result : Checked limits ib ab native raw slabs candidateHorizon checkpoints) :
    reconstruct slabs candidateHorizon checkpoints = some result.projection :=
  result.reconstructed

theorem CheckedInput.conserves_mapped_prefix
    {gl gb selected geometryRaw dl dib dab fieldRaw donorReference rl rib rab candidate
      registrationRaw candidateRaw receiverReference sl sib sab stock configurationRaw outputRaw
      limits ib ab native raw}
    (result : CheckedInput (gl := gl) (gb := gb) (selected := selected) (geometryRaw := geometryRaw)
      (dl := dl) (dib := dib) (dab := dab) (fieldRaw := fieldRaw) (donorReference := donorReference)
      (rl := rl) (rib := rib) (rab := rab) (candidate := candidate) (registrationRaw := registrationRaw)
      (candidateRaw := candidateRaw) (receiverReference := receiverReference)
      (sl := sl) (sib := sib) (sab := sab) (stock := stock) (configurationRaw := configurationRaw) (outputRaw := outputRaw)
      limits ib ab native raw)
    (cut : Fin (result.stockResult.receiver.donor.donor.result.slabs.length + 1)) :
    mappedPrefix result.stockResult.receiver.donor.donor.result.slabs cut =
      donorPrefix result.stockResult.receiver.donor.donor.result.slabs cut :=
  result.stockResult.receiver.donor.donor.conserves_signed_prefix cut

#print axioms Checked.original_projection
#print axioms Checked.exact_comparison
#print axioms CheckedInput.conserves_mapped_prefix

end GeoLean.Coupling.WaterCarbonMappedCheckpoints

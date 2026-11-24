import GeoLean.General.ScientificTypes
import GeoLean.Validation.SharedBiasOriginals

/-! Directional groundwater accounting for one R01 interface and period.
The caller supplies the support and the gross bands from the admitted
groundwater reconstruction and from the measured coupled budget ledger. -/

namespace GeoLean.Flooding.R01.GroundwaterDirections

open GeoLean.General (SourceIndex)
open GeoLean.Validation.SharedBiasOriginals (Document Decoded)
open GeoLean.Validation.SharedSystematicConsistency (Band realBand)
open GeoLean.Wire GeoLean.Wire.Fields
open Set

structure Period where
  registration : SourceIndex
  interfaceName : String
  groundwaterSupport : String
  receivingSupport : String
  window : Band
  deriving DecidableEq

def Period.Valid (period : Period) : Prop :=
  period.interfaceName ≠ "" ∧ period.groundwaterSupport ≠ "" ∧ period.receivingSupport ≠ "" ∧
    period.groundwaterSupport ≠ period.receivingSupport ∧ period.window.1 < period.window.2

instance (period : Period) : Decidable period.Valid := by
  unfold Period.Valid
  infer_instance

structure Gross where
  intoReceiver : Band
  outOfReceiver : Band
  deriving DecidableEq

def Gross.Valid (gross : Gross) : Prop :=
  0 ≤ gross.intoReceiver.1 ∧ gross.intoReceiver.1 ≤ gross.intoReceiver.2 ∧
    0 ≤ gross.outOfReceiver.1 ∧ gross.outOfReceiver.1 ≤ gross.outOfReceiver.2

instance (gross : Gross) : Decidable gross.Valid := by
  unfold Gross.Valid
  infer_instance

def Gross.receiver (gross : Gross) : Band :=
  (gross.intoReceiver.1 - gross.outOfReceiver.2, gross.intoReceiver.2 - gross.outOfReceiver.1)

def Gross.donor (gross : Gross) : Band :=
  (-gross.receiver.2, -gross.receiver.1)

structure Entry where
  period : Period
  gross : Gross

structure Checked (selected ledger : Entry) : Type where
  samePeriod : ledger.period = selected.period
  sameGross : ledger.gross = selected.gross
  validPeriod : selected.period.Valid
  validGross : selected.gross.Valid

inductive Refusal where
  | periodMismatch
  | grossMismatch
  | invalidPeriod
  | invalidGross
  deriving DecidableEq, Repr

def check (selected ledger : Entry) : Except Refusal (Checked selected ledger) := do
  let .isTrue samePeriod := inferInstanceAs (Decidable (ledger.period = selected.period))
    | throw .periodMismatch
  let .isTrue sameGross := inferInstanceAs (Decidable (ledger.gross = selected.gross))
    | throw .grossMismatch
  let .isTrue validPeriod := inferInstanceAs (Decidable selected.period.Valid)
    | throw .invalidPeriod
  let .isTrue validGross := inferInstanceAs (Decidable selected.gross.Valid)
    | throw .invalidGross
  return ⟨samePeriod, sameGross, validPeriod, validGross⟩

theorem Checked.exact_gross_directions {selected ledger : Entry} (checked : Checked selected ledger) :
    ledger.period = selected.period ∧ ledger.gross.intoReceiver = selected.gross.intoReceiver ∧
      ledger.gross.outOfReceiver = selected.gross.outOfReceiver :=
  ⟨checked.samePeriod, congrArg Gross.intoReceiver checked.sameGross,
    congrArg Gross.outOfReceiver checked.sameGross⟩

/-- Realized inward and outward volumes are shared across the two boundaries.
Their interval enclosures can be wide even though their combined contribution is exactly zero. -/
theorem Checked.conserves_realized_internal_transfer {selected ledger : Entry}
    (checked : Checked selected ledger) {incoming outgoing : ℝ}
    (insideIncoming : incoming ∈ realBand selected.gross.intoReceiver)
    (insideOutgoing : outgoing ∈ realBand selected.gross.outOfReceiver) :
    incoming - outgoing ∈ realBand ledger.gross.receiver ∧
      outgoing - incoming ∈ realBand ledger.gross.donor ∧
      (incoming - outgoing) + (outgoing - incoming) = 0 := by
  rw [checked.sameGross]
  refine ⟨?_, ?_, by ring⟩
  · simpa only [realBand, Gross.receiver, mem_Icc, Rat.cast_sub] using
      And.intro (sub_le_sub insideIncoming.1 insideOutgoing.2)
        (sub_le_sub insideIncoming.2 insideOutgoing.1)
  · have lower := sub_le_sub insideOutgoing.1 insideIncoming.2
    have upper := sub_le_sub insideOutgoing.2 insideIncoming.1
    simpa only [realBand, Gross.donor, Gross.receiver, mem_Icc, Rat.cast_neg, Rat.cast_sub, neg_sub] using
      And.intro lower upper

#print axioms Checked.exact_gross_directions
#print axioms Checked.conserves_realized_internal_transfer

structure Support where
  frame : String
  verticalDatum : String
  timeDatum : String
  window : Band

structure Selection where
  projection : SourceIndex
  ledger : SourceIndex
  registration : SourceIndex
  model : String
  witness : String
  runId : String
  receivingCompartment : String
  support : Support
  interfaceName : String
  accountingPeriod : Band

structure Originals where
  projection : Document
  ledger : Document

private abbrev Object := List (String × Value)

private def requiredText : Value → Option String
  | .string value => if value.isEmpty then none else some value
  | _ => none

private def expect (fields : Object) (name expected : String) : Option Unit :=
  field? fields name >>= literal? expected

private def interval (bits : Nat) : Value → Option Band
  | .array [lower, upper] => do
    let lower ← rational? bits lower
    let upper ← rational? bits upper
    guard (lower ≤ upper)
    return (lower, upper)
  | _ => none

private def window? (fields : Object) : Option Band :=
  field? fields "window_s" >>= interval 96

private def checkScope (support : Support) (fields : Object) (suffix : String) : Option Unit := do
  let frame := "frame" ++ suffix
  let vertical := "vertical_datum" ++ suffix
  let time := "time_datum" ++ suffix
  let scope ← field? fields "scope" >>= object? [frame, vertical, time, "window_s"]
  expect scope frame support.frame
  expect scope vertical support.verticalDatum
  expect scope time support.timeDatum
  guard ((← window? scope) = support.window)

private def spans (finish : ℚ) : ℚ → List Band → Bool
  | start, [] => start == finish
  | start, window :: rest => start == window.1 && decide (window.1 < window.2) && spans finish window.2 rest

private def inward := "water_into_receiver_m3"
private def outward := "water_out_of_receiver_m3"
private def donorSupport := "groundwater_support_sha256"
private def receiverSupport := "receiving_support_sha256"

private def quantities : List String :=
  ["water_exchange_m3", "carbon_exchange_kg_c", inward, outward,
    "carbon_into_receiver_kg_c", "carbon_out_of_receiver_kg_c"]

private def readGross (fields : Object) : Option Gross := do
  let flow : Gross := ⟨← field? fields inward >>= interval 4096, ← field? fields outward >>= interval 4096⟩
  guard flow.Valid
  return flow

private def readPeriod (selection : Selection) (fields : Object) : Option Period := do
  return ⟨selection.registration, selection.interfaceName,
    ← field? fields donorSupport >>= requiredText,
    ← field? fields receiverSupport >>= requiredText, selection.accountingPeriod⟩

private def readSlab (value : Value) : Option (Band × Gross) := do
  let slab ← object? ("window_s" :: quantities) value
  return (← window? slab, ← readGross slab)

private def totalGross (slabs : List (Band × Gross)) : Option Gross :=
  let cap : Nat := 2 ^ 4096
  let fits := fun (value : ℚ) => value.num.natAbs < cap && value.den < cap
  let plus := fun (left right : Band) => (left.1 + right.1, left.2 + right.2)
  slabs.foldlM (fun acc (_, gross) => do
    let entering := plus acc.intoReceiver gross.intoReceiver
    let leaving := plus acc.outOfReceiver gross.outOfReceiver
    guard (fits entering.1 && fits entering.2 && fits leaving.1 && fits leaving.2)
    return ⟨entering, leaving⟩) ⟨(0, 0), (0, 0)⟩

structure Projection where
  interfaces : List String
  windows : List Band
  entry : Entry

def decodeProjection (selection : Selection) (value : Value) : Option Projection := do
  let row ← object? ["format", "registration_sha256", "model_sha256", "witness_sha256",
    "scope", "receiving_compartment", "interfaces", "periods", "horizon"] value
  expect row "format" "scicert-native-groundwater-exchange-projection/1"
  expect row "registration_sha256" selection.registration.digest
  expect row "model_sha256" selection.model
  expect row "witness_sha256" selection.witness
  expect row "receiving_compartment" selection.receivingCompartment
  checkScope selection.support row ""
  let windows ← field? row "periods" >>= array? (fun period => do
    let period ← object? ("window_s" :: quantities) period
    window? period)
  let window := selection.accountingPeriod
  guard (spans selection.support.window.2 selection.support.window.1 windows && windows.contains window)
  let some (.object interfaces) := field? row "interfaces" | none
  let route ← field? interfaces selection.interfaceName >>= object? [donorSupport, receiverSupport, "slabs"]
  let period ← readPeriod selection route
  let slabs ← field? route "slabs" >>= array? readSlab
  guard (spans selection.support.window.2 selection.support.window.1 (slabs.map Prod.fst))
  let within := slabs.filter fun (time, _) => window.1 ≤ time.1 && time.2 ≤ window.2
  guard (spans window.2 window.1 (within.map Prod.fst))
  return ⟨interfaces.map Prod.fst, windows, ⟨period, ← totalGross within⟩⟩

private def storageRoster (period : Object) (name : String) : Option (List String) := do
  let volumes ← field? period name >>= array? (fun value => do
    let row ← object? ["control_volume", "initial", "final"] value
    let initial ← field? row "initial" >>= interval 96
    let final ← field? row "final" >>= interval 96
    guard (0 ≤ initial.1 ∧ 0 ≤ final.1)
    field? row "control_volume" >>= requiredText)
  guard (!volumes.isEmpty ∧ volumes.Nodup)
  return volumes

def decodeLedger (selection : Selection) (projection : Projection) (value : Value) : Option Entry := do
  let ledger ← object? ["format", "scope", "run_id", "groundwater_registration_sha256",
    "receiving_compartment", "periods"] value
  expect ledger "format" "scicert-flooding-r01-water-sediment-ledger/1"
  expect ledger "run_id" selection.runId
  expect ledger "groundwater_registration_sha256" selection.registration.digest
  expect ledger "receiving_compartment" selection.receivingCompartment
  checkScope selection.support ledger "_sha256"
  let entries ← field? ledger "periods" >>= array? (fun period => do
    let period ← object? ["window_s", "groundwater_terms", "water_storage_and_fluxes",
      "sediment_storage_and_fluxes"] period
    let water ← storageRoster period "water_storage_and_fluxes"
    let sediment ← storageRoster period "sediment_storage_and_fluxes"
    guard (List.Perm water sediment)
    return (← window? period, period))
  guard (entries.map Prod.fst = projection.windows)
  let selected ← entries.lookup selection.accountingPeriod
  let terms ← field? selected "groundwater_terms" >>= object? projection.interfaces
  let row ← field? terms selection.interfaceName >>= object? [donorSupport, receiverSupport, inward, outward]
  return ⟨← readPeriod selection row, ← readGross row⟩

inductive OriginalRefusal where
  | originalMismatch
  | projectionRejected
  | ledgerRejected
  | directions (reason : Refusal)
  deriving DecidableEq, Repr

structure CheckedOriginals (selection : Selection) (originals : Originals) (limits : Limits) where
  exactOriginals : originals.projection.Binds selection.projection ∧ originals.ledger.Binds selection.ledger
  projection : Decoded (decodeProjection selection) originals.projection limits
  ledger : Decoded (decodeLedger selection projection.val) originals.ledger limits
  directions : Checked projection.val.entry ledger.val

/-- Reconstruct the selected direction bands from the approved projection and the published ledger.
Independent digest measurement, release authentication and provenance of the upstream projection are premises. -/
def checkOriginals (selection : Selection) (originals : Originals) (limits : Limits) :
    Except OriginalRefusal (CheckedOriginals selection originals limits) := do
  let .isTrue exactOriginals := inferInstanceAs
    (Decidable (originals.projection.Binds selection.projection ∧ originals.ledger.Binds selection.ledger))
    | throw .originalMismatch
  let some ⟨projected, projectionExact⟩ := (decodeBytes (decodeProjection selection) originals.projection.contents limits).attach
    | throw .projectionRejected
  let some ⟨reported, ledgerExact⟩ := (decodeBytes (decodeLedger selection projected) originals.ledger.contents limits).attach
    | throw .ledgerRejected
  let directions ← (check projected.entry reported).mapError .directions
  return ⟨exactOriginals, ⟨projected, projectionExact⟩, ⟨reported, ledgerExact⟩, directions⟩

theorem CheckedOriginals.exact_source_documents {selection originals limits}
    (checked : CheckedOriginals selection originals limits) :
    (∃ value, Grammar.ByteDocument originals.projection.contents value ∧
      Grammar.Admissible limits originals.projection.contents value ∧
      decodeProjection selection value = some checked.projection.val) ∧
    (∃ value, Grammar.ByteDocument originals.ledger.contents value ∧
      Grammar.Admissible limits originals.ledger.contents value ∧
      decodeLedger selection checked.projection.val value = some checked.ledger.val) :=
  ⟨decodeBytes_sound checked.projection.property, decodeBytes_sound checked.ledger.property⟩

#print axioms CheckedOriginals.exact_source_documents

end GeoLean.Flooding.R01.GroundwaterDirections

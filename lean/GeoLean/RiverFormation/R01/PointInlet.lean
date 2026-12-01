import GeoLean.RiverFormation.R01.InitiationTrigger
import GeoLean.Wire.Fields
import GeoLean.Wire.Graph.EnvelopeTypes
import Mathlib.Tactic.NormNum

/-! A source-point inflow represented as one areal term on a selected drainage cell.
The modeled cell and its area remain chart premises. The archive supplies a nominal
interval flow and leaves the initial instantaneous reading missing. -/

namespace GeoLean.RiverFormation.R01.PointInlet

open GeoLean.Wire GeoLean.Wire.Fields

structure ArchivePins where
  selection : String
  table : String

structure NominalInterval where
  start : ℚ
  finish : ℚ
  discharge : ℚ
  deriving DecidableEq, Repr

private def ensure (condition : Prop) [Decidable condition] : Option Unit :=
  if condition then some () else none

private def text? : Value → Option String
  | .string value => some value
  | _ => none

private def decimal? (value : Value) : Option ℚ := do
  let text ← text? value
  let digits := text.toList
  ensure (digits.length ≤ 18)
  let (integer, suffix) := digits.span (· != '.')
  let whole ← NumericText.unsigned? integer
  match suffix with
  | [] => return whole
  | '.' :: fraction =>
    let tail ← NumericText.unsigned? fraction
    return (whole : ℚ) + (tail : ℚ) / (10 ^ fraction.length : ℕ)
  | _ => none

private def scaled? (value : Value) : Option ℚ :=
  rational? 64 value <|> decimal? value

private def scan? (index : Nat) (name : String) (value : Value) :
    Option (ℚ × Option ℚ) := do
  let fields ← object? ["index", "dem_name", "elapsed_minutes_original", "elapsed_seconds",
    "inlet_discharge_l_per_min_original", "inlet_discharge_m3_per_s"] value
  let idx ← field? fields "index" >>= natural? 1
  ensure (idx = index)
  literal? name (← field? fields "dem_name")
  let minutes ← field? fields "elapsed_minutes_original" >>= decimal?
  let seconds ← field? fields "elapsed_seconds" >>= scaled?
  ensure (seconds = minutes * 60)
  let raw ← field? fields "inlet_discharge_l_per_min_original"
  let projected ← field? fields "inlet_discharge_m3_per_s"
  match raw, projected with
  | .string "NA", .null => return (seconds, none)
  | _, _ =>
    let litres ← decimal? raw
    let flow ← scaled? projected
    ensure (flow = litres / 60000)
    return (seconds, some flow)

private def bool? (expected : Bool) : Value → Option Unit
  | .bool value => ensure (value = expected)
  | _ => none

def decode (pins : ArchivePins) (value : Value) : Option NominalInterval := do
  let fields ← object? ["format", "selection_sha256", "input_table_sha256", "scans",
    "first_interval_seconds", "first_interval_inlet_discharge_m3_per_s",
    "scan_zero_at_experiment_origin", "scan_zero_inlet_zero",
    "channel_initiation_established", "morphology_columns_emitted"] value
  literal? "scicert-river-r01-flume-clock-projection/1" (← field? fields "format")
  ensure (Graph.digestSyntax pins.selection ∧ Graph.digestSyntax pins.table ∧ pins.selection ≠ pins.table)
  literal? pins.selection (← field? fields "selection_sha256")
  literal? pins.table (← field? fields "input_table_sha256")
  bool? true (← field? fields "scan_zero_at_experiment_origin")
  bool? false (← field? fields "channel_initiation_established")
  bool? false (← field? fields "morphology_columns_emitted")
  let .null ← field? fields "scan_zero_inlet_zero" | none
  let .array [initialValue, followingValue] ← field? fields "scans" | none
  let (initial, none) ← scan? 0 "XYZ_0" initialValue | none
  let (following, some discharge) ← scan? 1 "XYZ_1" followingValue | none
  let [start, finish] ← field? fields "first_interval_seconds" >>= array? scaled? | none
  let flow ← field? fields "first_interval_inlet_discharge_m3_per_s" >>= scaled?
  ensure (initial = 0 ∧ initial = start ∧ following = finish ∧ start < finish ∧
    flow = discharge ∧ 0 < flow)
  return ⟨start, finish, flow⟩

def reopen (pins : ArchivePins) (raw : List UInt8) : Option NominalInterval :=
  decodeBytes (decode pins) raw ⟨2048, 8, 128, 128⟩

theorem reopenedBytes {pins raw interval} (checked : reopen pins raw = some interval) :
    ∃ value, Grammar.ByteDocument raw value ∧
      Grammar.Admissible ⟨2048, 8, 128, 128⟩ raw value ∧ decode pins value = some interval :=
  decodeBytes_sound checked

noncomputable section

open scoped BigOperators
open GeoLean.RiverFormation.R01.InitiationTrigger

def pointRate {cells : ℕ} (inlet : Fin cells) (discharge : ℝ) (cell : Fin cells) : ℝ :=
  if cell = inlet then discharge else 0

def arealRate {cells : ℕ} (area : Fin cells → ℝ) (inlet : Fin cells) (discharge : ℝ)
    (cell : Fin cells) : ℝ :=
  pointRate inlet discharge cell / area cell

theorem inputAtCell {cells : ℕ} (area : Fin cells → ℝ) (inlet : Fin cells) (discharge : ℝ)
    (positive : ∀ cell, 0 < area cell) (cell : Fin cells) :
    area cell * arealRate area inlet discharge cell = pointRate inlet discharge cell := by
  rw [arealRate, mul_comm]
  exact div_mul_cancel₀ _ (ne_of_gt (positive cell))

theorem exportRate_eq_inlet {cells : ℕ} (network : Drainage cells)
    (area : Fin cells → ℝ) (inlet : Fin cells) (discharge : ℝ)
    (positive : ∀ cell, 0 < area cell) {outflow : Fin cells → ℝ}
    (routes : network.Routes (fun cell => area cell * arealRate area inlet discharge cell) outflow) :
    (∑ cell, outflow cell * network.exportFraction cell) = discharge := by
  rw [network.export_eq_runoff routes]
  simp [inputAtCell area inlet discharge positive, pointRate]

theorem nominalExportVolume_eq_inlet {cells : ℕ} (network : Drainage cells)
    (area : Fin cells → ℝ) (inlet : Fin cells) (interval : NominalInterval)
    (positive : ∀ cell, 0 < area cell) {outflow : Fin cells → ℝ}
    (routes : network.Routes (fun cell => area cell * arealRate area inlet interval.discharge cell) outflow) :
    (∑ cell, outflow cell * network.exportFraction cell) *
      ((interval.finish : ℝ) - interval.start) =
    (interval.discharge : ℝ) * ((interval.finish : ℝ) - interval.start) := by
  rw [exportRate_eq_inlet network area inlet interval.discharge positive routes]

end
end GeoLean.RiverFormation.R01.PointInlet

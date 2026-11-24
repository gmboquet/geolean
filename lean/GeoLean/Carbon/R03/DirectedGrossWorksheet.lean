import GeoLean.Validation.SharedSystematicConsistency
import GeoLean.Wire.Fields
import GeoLean.Wire.Graph.EnvelopeTypes

/-! The selected Carbon R03 gross worksheet amount is unsigned. Its declared
direction determines the sign of its stock contribution. Authentication,
empirical calibration coverage and the receiver dynamics remain premises. -/
namespace GeoLean.Carbon.R03.DirectedGrossWorksheet

open GeoLean.Validation.SharedSystematicConsistency (Band realBand)
open GeoLean.Wire GeoLean.Wire.Fields Set

inductive Direction where
  | incoming
  | outgoing
  deriving DecidableEq, Repr

def Direction.contribution (direction : Direction) (amount : ℝ) : ℝ :=
  match direction with
  | .incoming => amount
  | .outgoing => -amount

def Direction.orient (direction : Direction) (band : Band) : Band :=
  match direction with
  | .incoming => band
  | .outgoing => (-band.2, -band.1)

private theorem Direction.involution (direction : Direction) (amount : ℝ) :
    direction.contribution (direction.contribution amount) = amount := by
  cases direction <;> simp [Direction.contribution]

private theorem Direction.in_oriented_iff (direction : Direction) (band : Band) (amount : ℝ) :
    amount ∈ realBand (direction.orient band) ↔ direction.contribution amount ∈ realBand band := by
  cases direction
  · rfl
  · simp only [Direction.orient, Direction.contribution, realBand, mem_Icc, Rat.cast_neg]
    constructor <;> intro h <;> exact ⟨by linarith [h.2], by linarith [h.1]⟩

structure Calibration where
  scale : ℚ
  offset : ℚ
  radius : ℚ

def Calibration.center (fit : Calibration) (reading : ℚ) : ℚ :=
  fit.scale * reading + fit.offset

def Calibration.band (fit : Calibration) (reading : ℚ) : Band :=
  (fit.center reading - fit.radius, fit.center reading + fit.radius)

/-- The exact worksheet band is the image of the bounded additive calibration error. -/
theorem calibratedAmount_iff (fit : Calibration) (reading : ℚ) (amount : ℝ) :
    amount ∈ realBand (fit.band reading) ↔
      ∃ error ∈ realBand (-fit.radius, fit.radius), amount = (fit.center reading : ℝ) + error := by
  simp only [Calibration.band, realBand, mem_Icc, Rat.cast_neg, Rat.cast_sub, Rat.cast_add]
  constructor
  · intro inside
    exact ⟨amount - (fit.center reading : ℝ), ⟨by linarith [inside.1], by linarith [inside.2]⟩, by linarith⟩
  · rintro ⟨error, ⟨lo, hi⟩, same⟩
    exact ⟨by linarith, by linarith⟩

structure Original where
  measuredDigest : String
  bytes : List UInt8

structure Documents where
  targetMap : Original
  configuration : Original
  procedure : Original
  calibration : Original
  worksheet : Original
  measurement : Original

def Documents.pins (documents : Documents) : List String :=
  [documents.targetMap.measuredDigest, documents.configuration.measuredDigest, documents.procedure.measuredDigest,
    documents.calibration.measuredDigest, documents.worksheet.measuredDigest, documents.measurement.measuredDigest]

structure Selected where
  pins : List String
  flux : String
  series : String

structure GrossRow where
  direction : Direction
  fit : Calibration
  reading : ℚ
  reported : Band

private def at? (value : Value) (name : String) : Option Value :=
  match value with
  | .object fields => field? fields name
  | _ => none

private def same (p : Prop) [Decidable p] : Option Unit :=
  if p then some () else none

private def label? : Value → Option String
  | .string value => if 0 < value.length ∧ value.length ≤ 128 ∧ value.toList.head?.all (fun c => !c.isWhitespace) = true ∧
      value.toList.getLast?.all (fun c => !c.isWhitespace) = true
      then some value else none
  | _ => none

private def band? : Value → Option Band
  | .array [lo, hi] => do
    let lower ← rational? 4096 lo
    let upper ← rational? 4096 hi
    same (lower ≤ upper)
    return (lower, upper)
  | _ => none

private def matchField (a b : Value) (name : String) : Option Unit := do
  let actual ← at? a name
  let expected ← at? b name
  same (actual = expected)

private def grossDirection? : Value → Option Direction
  | .string "in" => some .incoming
  | .string "out" => some .outgoing
  | _ => none

private def grossKeys := ["compartment", "time_datum", "window", "flux_id", "direction", "counterparty", "amount_unit"]
private def identityKeys := ["measurement_series_sha256", "measurement_procedure_sha256"]
private def lateralFlux := "lateral-carbon-mass"

private def decodeGross (selected : Selected) (documents : Documents) (limits : Limits) : Option GrossRow := do
  let target ← decodeBytes some documents.targetMap.bytes limits
  let configuration ← decodeBytes some documents.configuration.bytes limits
  let procedure ← decodeBytes some documents.procedure.bytes limits
  let calibration ← decodeBytes some documents.calibration.bytes limits
  let worksheet ← decodeBytes some documents.worksheet.bytes limits
  let measurement ← decodeBytes some documents.measurement.bytes limits
  let targetScope ← at? target "scope"
  at? target "format" >>= literal? "scicert-carbon-r03-target-map/1"
  at? target "case_id" >>= literal? "CARBON"
  at? target "regime_cell" >>= literal? "river_wetland_and_lateral_fluxes"
  at? target "receiver_configuration_sha256" >>= literal? documents.configuration.measuredDigest
  matchField target configuration "receiver_input_sha256"
  let outputs ← at? target "required_outputs" >>= array? label?
  same ("gross_flux_observations" ∈ outputs ∧ "field_worksheet_reconstruction" ∈ outputs)
  at? configuration "format" >>= literal? "scicert-water-carbon-stock-configuration/3"
  let fluxes ← at? target "gross_flux_roles" >>= array? label?
  same (fluxes.Nodup ∧ selected.flux ∈ fluxes ∧ lateralFlux ∉ fluxes)
  let path ← at? configuration "gross_nonlateral_fluxes" >>= fun paths => at? paths selected.flux
  let direction ← at? path "direction" >>= grossDirection?
  let counterparty ← at? path "counterparty" >>= label?
  let compartment ← at? configuration "compartment" >>= label?
  same (counterparty ≠ compartment ∧ counterparty ≠ "lateral-water-remap")
  let _ ← ["compartment", "time_datum", "window"].mapM (matchField configuration targetScope)
  let window ← at? configuration "window"
  let (start, stop) ← band? window
  same (start < stop)
  let support ← at? procedure "support"
  let _ ← object? grossKeys support
  let _ ← ["compartment", "time_datum", "window"].mapM (matchField support configuration)
  let _ ← ["direction", "counterparty"].mapM (matchField support path)
  at? support "flux_id" >>= literal? selected.flux
  at? support "amount_unit" >>= literal? "kg-C"
  let _ ← object? ["format", "measurement_series_sha256", "support", "kind", "reviewer",
    "channels", "shared_calibration_basis"] procedure
  at? procedure "format" >>= literal? "scicert-water-carbon-worksheet-procedure/1"
  at? procedure "kind" >>= literal? "gross"
  at? procedure "measurement_series_sha256" >>= literal? selected.series
  same (at? procedure "shared_calibration_basis" = some (.object []))
  let channels ← at? procedure "channels" >>= object? ["amount"]
  let spec ← field? channels "amount"
  let _ ← object? ["instrument_id", "raw_unit", "output_unit", "calibration_sha256"] spec
  at? spec "output_unit" >>= literal? "kg-C"
  let _ ← at? spec "instrument_id" >>= label?
  at? spec "calibration_sha256" >>= literal? documents.calibration.measuredDigest
  let _ ← object? ["format", "instrument_id", "raw_unit", "output_unit", "time_datum", "input_range",
    "valid_time_s", "scale", "offset", "independent_error", "basis_sensitivities"] calibration
  at? calibration "format" >>= literal? "scicert-water-carbon-worksheet-calibration/1"
  let _ ← ["instrument_id", "raw_unit", "output_unit"].mapM (matchField spec calibration)
  matchField support calibration "time_datum"
  same (at? calibration "basis_sensitivities" = some (.object []))
  let (first, last) ← at? calibration "valid_time_s" >>= band?
  same (first ≤ start ∧ stop ≤ last)
  let (minReading, maxReading) ← at? calibration "input_range" >>= band?
  let fit : Calibration := ⟨← at? calibration "scale" >>= rational? 4096,
    ← at? calibration "offset" >>= rational? 4096, ← at? calibration "independent_error" >>= rational? 4096⟩
  same (fit.scale ≠ 0 ∧ 0 ≤ fit.radius)
  let _ ← object? (["format", "support", "collected_at", "readings"] ++ identityKeys) worksheet
  at? worksheet "format" >>= literal? "scicert-water-carbon-field-worksheet/1"
  matchField procedure worksheet "support"
  at? worksheet "measurement_series_sha256" >>= literal? selected.series
  at? worksheet "measurement_procedure_sha256" >>= literal? documents.procedure.measuredDigest
  let .integer collection ← at? worksheet "collected_at" | none
  same (0 ≤ collection)
  let readings ← at? worksheet "readings" >>= object? ["amount"]
  let reading ← field? readings "amount"
  let _ ← object? ["instrument_id", "unit", "value", "time_s"] reading
  matchField spec reading "instrument_id"
  let rawUnit ← at? spec "raw_unit" >>= label?
  at? reading "unit" >>= literal? rawUnit
  same (at? reading "time_s" = some window)
  let value ← at? reading "value" >>= rational? 4096
  same (minReading ≤ value ∧ value ≤ maxReading ∧ 0 ≤ (fit.band value).1)
  let _ ← object? (["format", "collected_at", "source_original_sha256", "gross_amount_interval_kg_c"]
    ++ grossKeys ++ identityKeys) measurement
  at? measurement "format" >>= literal? "scicert-water-carbon-gross-flux-measurement/1"
  at? measurement "source_original_sha256" >>= literal? documents.worksheet.measuredDigest
  let _ ← grossKeys.mapM (matchField support measurement)
  let _ ← (identityKeys ++ ["collected_at"]).mapM (matchField worksheet measurement)
  return ⟨direction, fit, value, ← at? measurement "gross_amount_interval_kg_c" >>= band?⟩

structure Checked (selected : Selected) (documents : Documents) (limits : Limits) where
  row : GrossRow
  source_exact : documents.pins = selected.pins
  fields_exact : decodeGross selected documents limits = some row
  reported_exact : row.reported = row.fit.band row.reading

inductive Failure where
  | originalMismatch
  | sourceScopeRejected
  | amountMismatch
  deriving Repr, DecidableEq

def check (selected : Selected) (documents : Documents) (limits : Limits) :
    Except Failure (Checked selected documents limits) :=
  if h : documents.pins = selected.pins then
    if (selected.series :: selected.pins).Nodup ∧
        (selected.series :: selected.pins).all Graph.digestSyntax = true then
      match exact : decodeGross selected documents limits with
      | none => .error .sourceScopeRejected
      | some row =>
        if e : row.reported = row.fit.band row.reading then .ok ⟨row, h, exact, e⟩
        else .error .amountMismatch
    else .error .originalMismatch
  else .error .originalMismatch

/-- Negate the quantity and reverse both endpoints only for the selected outgoing role. -/
theorem Checked.directedContribution_iff {selected documents limits}
    (checked : Checked selected documents limits) (contribution : ℝ) :
    contribution ∈ realBand (checked.row.direction.orient checked.row.reported) ↔
      ∃ error ∈ realBand (-checked.row.fit.radius, checked.row.fit.radius),
        contribution = checked.row.direction.contribution ((checked.row.fit.center checked.row.reading : ℝ) + error) := by
  rw [checked.reported_exact, Direction.in_oriented_iff, calibratedAmount_iff]
  constructor
  · rintro ⟨error, inside, exact⟩
    refine ⟨error, inside, ?_⟩
    simpa only [Direction.involution] using congrArg checked.row.direction.contribution exact
  · rintro ⟨error, inside, exact⟩
    refine ⟨error, inside, ?_⟩
    simpa only [Direction.involution] using congrArg checked.row.direction.contribution exact

#print axioms calibratedAmount_iff
#print axioms Checked.directedContribution_iff
end GeoLean.Carbon.R03.DirectedGrossWorksheet

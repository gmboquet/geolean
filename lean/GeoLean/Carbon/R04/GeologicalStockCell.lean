import GeoLean.Coupling.TimeGeology
import GeoLean.Wire.Fields
import GeoLean.Wire.Graph.EnvelopeTypes

/-! One geological (pre-continuation) Carbon stock cell from original
TIME-GEOLOGY transport. The host's authenticated FIT_ONLY projection and
the selected affine retention law remain empirical premises. -/
namespace GeoLean.Carbon.R04.GeologicalStockCell

open GeoLean.Coupling.TimeGeology (Point Field QuantityLaw)
open GeoLean.Wire GeoLean.Wire.Fields Set

abbrev Band := ℚ × ℚ

structure DatedLaw where
  intercept : ℚ
  slope : ℚ

def DatedLaw.eval (law : DatedLaw) (point : Point) : ℚ :=
  law.intercept + law.slope * point.2

def DatedLaw.affine (law : DatedLaw) : Field :=
  AffineMap.const ℚ Point law.intercept + law.slope • (LinearMap.snd ℚ ℚ ℚ).toAffineMap

@[simp] theorem DatedLaw.affine_apply (law : DatedLaw) (point : Point) :
    law.affine point = law.eval point := by
  rfl

structure StockLaw where
  older : DatedLaw
  younger : DatedLaw
  opening : ℚ
  accumulation : ℚ

def StockLaw.duration (law : StockLaw) (point : Point) : ℚ :=
  law.older.eval point - law.younger.eval point

def StockLaw.retained (law : StockLaw) (point : Point) : ℚ :=
  law.opening + law.accumulation * law.duration point

def StockLaw.retainedAffine (law : StockLaw) : Field :=
  let quantities : QuantityLaw := ⟨law.opening, law.accumulation, 0⟩
  quantities.historical (law.older.affine - law.younger.affine)

@[simp] theorem StockLaw.retainedAffine_apply (law : StockLaw) (point : Point) :
    law.retainedAffine point = law.retained point := by
  simp [StockLaw.retainedAffine, QuantityLaw.historical, StockLaw.retained, StockLaw.duration]

private def envelope : ℚ → List ℚ → Band
  | first, [] => (first, first)
  | first, next :: rest =>
    let tail := envelope next rest
    (min first tail.1, max first tail.2)

private theorem envelope_covers {value first : ℚ} {rest : List ℚ} (member : value ∈ first :: rest) :
    value ∈ Icc (envelope first rest).1 (envelope first rest).2 := by
  induction rest generalizing first with
  | nil =>
    have equal : value = first := by simpa using member
    simp [equal, envelope]
  | cons next rest ih =>
    change min first (envelope next rest).1 ≤ value ∧ value ≤ max first (envelope next rest).2
    rcases List.mem_cons.mp member with equal | remaining
    · subst value
      exact ⟨min_le_left .., le_max_left ..⟩
    · have inside := ih remaining
      exact ⟨(min_le_right _ _).trans inside.1, inside.2.trans (le_max_right _ _)⟩

def StockLaw.bounds (law : StockLaw) (first : Point) (rest : List Point) : Band :=
  envelope (law.retained first) (rest.map law.retained)

/-- Because the retained stock is affine, the verified vertex bounds extend
to the whole joint fit cell without replacing it by a coordinate box. -/
theorem StockLaw.encloses_fit_cell (law : StockLaw) (first : Point) (rest : List Point) {point : Point}
    (admitted : point ∈ convexHull ℚ {p | p ∈ first :: rest}) :
    law.retained point ∈ Icc (law.bounds first rest).1 (law.bounds first rest).2 := by
  let stockInterval := Icc (law.bounds first rest).1 (law.bounds first rest).2
  have included : {p | p ∈ first :: rest} ⊆ law.retainedAffine ⁻¹' stockInterval := by
    intro candidate support
    have inValues : law.retained candidate ∈ (first :: rest).map law.retained :=
      List.mem_map.mpr ⟨candidate, support, rfl⟩
    rw [List.map_cons] at inValues
    simpa only [Set.mem_preimage, StockLaw.retainedAffine_apply, stockInterval, StockLaw.bounds]
      using envelope_covers inValues
  have convex : Convex ℚ (law.retainedAffine ⁻¹' stockInterval) :=
    (convex_Icc (𝕜 := ℚ) _ _).affine_preimage _
  have inside := convexHull_min included convex admitted
  simpa only [Set.mem_preimage, StockLaw.retainedAffine_apply, stockInterval] using inside

structure Original where
  measuredDigest : String
  bytes : List UInt8

structure Documents where
  request : Original
  materials : Original
  fitProjection : Original
  receiver : Original

def Documents.pins (documents : Documents) : List String :=
  [documents.request.measuredDigest, documents.materials.measuredDigest,
    documents.fitProjection.measuredDigest, documents.receiver.measuredDigest]

structure Selected where
  pins : List String
  receiverId : String
  history : String
  cell : Nat

structure Vertex where
  point : Point
  older : ℚ
  younger : ℚ
  duration : ℚ
  stock : ℚ
  deriving DecidableEq, Repr

def StockLaw.project (law : StockLaw) (point : Point) : Vertex :=
  ⟨point, law.older.eval point, law.younger.eval point, law.duration point, law.retained point⟩

structure Cell where
  law : StockLaw
  first : Point
  rest : List Point
  reported : List Vertex

private def at? (value : Value) (name : String) : Option Value :=
  match value with
  | .object fields => field? fields name
  | _ => none

private def text? : Value → Option String
  | .string value => some value
  | _ => none

private def same (p : Prop) [Decidable p] : Option Unit :=
  if p then some () else none

private def matchField (a b : Value) (name : String) : Option Unit := do
  let expected ← at? a name
  let actual ← at? b name
  same (expected = actual)

private def pair? (decode : Value → Option ℚ) : Value → Option Point
  | .array [first, second] => Prod.mk <$> decode first <*> decode second
  | _ => none

private def ageLaw? (row : Value) : Option DatedLaw := do
  let (intercept, slope) ← pair? (rational? 8192) row
  return ⟨intercept, slope⟩

private def vertex? (value : Value) : Option Vertex := do
  let fields ← object? ["parameters", "older_age_bp_years", "younger_age_bp_years",
    "duration_bp_years", "burial_m", "retained_carbon_kg", "retained_dry_sediment_kg"] value
  let get := field? fields
  return ⟨← get "parameters" >>= pair? (rational? 8192), ← get "older_age_bp_years" >>= rational? 8192,
    ← get "younger_age_bp_years" >>= rational? 8192, ← get "duration_bp_years" >>= rational? 8192,
    ← get "retained_carbon_kg" >>= rational? 8192⟩

private def cell? (history : Value) (roster : String) (cell : Nat) : Option Value := do
  let .array rows ← at? history roster | none
  let rows ← rows.mapM fun row => do
    let index ← at? row "calibration_cell" >>= natural? (2^64 - 1)
    return (index, row)
  same ((rows.map Prod.fst).Nodup)
  rows.lookup cell

private def scopeKeys := ["frame", "section", "older_event", "younger_event"]

private def decodeCell (selected : Selected) (documents : Documents) (limits : Limits) : Option Cell := do
  let request ← decodeBytes some documents.request.bytes limits
  let materials ← decodeBytes some documents.materials.bytes limits
  let fit ← decodeBytes some documents.fitProjection.bytes limits
  let receiver ← decodeBytes some documents.receiver.bytes limits
  at? request "format" >>= literal? "scicert-time-geology-transfer-request/1"
  at? request "materials_sha256" >>= literal? documents.materials.measuredDigest
  at? materials "format" >>= literal? "scicert-time-geology-materials/1"
  let _ ← ["frame", "section"].mapM (matchField request materials)
  at? fit "scope" >>= literal? "FIT_ONLY"
  same (at? fit "heldout_validation_established" = some (.bool false))
  let chronology ← at? request "chronologies" >>= fun pins => at? pins "baseline" >>= text?
  same (Graph.digestSyntax chronology = true)
  at? fit "chronology_sha256" >>= literal? chronology
  at? receiver "format" >>= literal? "scicert-time-geology-receiver-input/1"
  at? receiver "case_id" >>= literal? "CARBON"
  at? receiver "receiver_id" >>= literal? selected.receiverId
  at? receiver "role" >>= literal? "baseline"
  at? receiver "axis" >>= literal? "calendar-year-BP1950"
  at? receiver "chronology_sha256" >>= literal? chronology
  at? receiver "materials_sha256" >>= literal? documents.materials.measuredDigest
  same (at? receiver "present_transport_sha256" = some .null)
  let _ ← scopeKeys.mapM (matchField request receiver)
  matchField fit receiver "parameter_order"
  let [calibration, deposition] ← at? fit "parameter_order" >>= array? text? | none
  same (calibration ≠ deposition)
  let olderId ← at? request "older_event" >>= text?
  let youngerId ← at? request "younger_event" >>= text?
  same (olderId ≠ youngerId)
  let locations ← at? fit "event_locations"
  let _ ← [olderId, youngerId].mapM fun event => do
    let location ← at? locations event
    at? location "id" >>= literal? event
    matchField request location "section"
  let history ← at? fit "histories" >>= fun histories => at? histories selected.history
  let ages ← at? history "event_ages"
  let older ← at? ages olderId >>= ageLaw?
  let younger ← at? ages youngerId >>= ageLaw?
  let material ← at? materials "histories" >>= fun histories => at? histories selected.history
  let opening ← at? material "opening_carbon_kg" >>= rational? 4096
  let rate ← at? material "retained_carbon_kg_per_bp_year" >>= rational? 4096
  same (0 ≤ opening ∧ 0 ≤ rate)
  let law : StockLaw := ⟨older, younger, opening, rate⟩
  let fitCell ← cell? history "fit_support" selected.cell
  let first :: rest ← at? fitCell "vertices" >>= array? (pair? (rational? 8192)) | none
  same ((first :: rest).all (fun point => decide (0 ≤ law.duration point)) = true ∧
    (first :: rest).any (fun point => decide (0 < law.duration point)) = true)
  let reportedHistory ← at? receiver "histories" >>= fun histories => at? histories selected.history
  matchField material reportedHistory "facies_id"
  let reportedCell ← cell? reportedHistory "cells" selected.cell
  let reported ← at? reportedCell "vertices" >>= array? vertex?
  return ⟨law, first, rest, reported⟩

structure Checked (selected : Selected) (documents : Documents) (limits : Limits) where
  cell : Cell
  originals_exact : documents.pins = selected.pins
  decoded_exact : decodeCell selected documents limits = some cell
  vertices_exact : cell.reported = (cell.first :: cell.rest).map cell.law.project

inductive Failure where
  | originalMismatch
  | scopeRejected
  | vertexMismatch
  deriving Repr, DecidableEq

def check (selected : Selected) (documents : Documents) (limits : Limits) :
    Except Failure (Checked selected documents limits) :=
  if original : documents.pins = selected.pins then
    if selected.pins.Nodup ∧ selected.pins.all Graph.digestSyntax = true then
      match decoded : decodeCell selected documents limits with
      | none => .error .scopeRejected
      | some cell =>
        if exact : cell.reported = (cell.first :: cell.rest).map cell.law.project then
          .ok ⟨cell, original, decoded, exact⟩
        else .error .vertexMismatch
    else .error .originalMismatch
  else .error .originalMismatch

def reportedStockBand : List Vertex → Option Band
  | [] => none
  | first :: rest => some (envelope first.stock (rest.map Vertex.stock))

/-- The retained reported carbon entries are the exact vertex images.
Their finite range encloses every point in the same original fit cell. -/
theorem Checked.retainedCarbon_enclosed {selected documents limits}
    (checked : Checked selected documents limits) {point : Point}
    (admitted : point ∈ convexHull ℚ {p | p ∈ checked.cell.first :: checked.cell.rest}) :
    ∃ band, reportedStockBand checked.cell.reported = some band ∧
      checked.cell.law.retained point ∈ Icc band.1 band.2 := by
  refine ⟨checked.cell.law.bounds checked.cell.first checked.cell.rest, ?_,
    checked.cell.law.encloses_fit_cell checked.cell.first checked.cell.rest admitted⟩
  rw [checked.vertices_exact]
  simp [reportedStockBand, StockLaw.bounds, Function.comp_def, StockLaw.project]

#print axioms StockLaw.encloses_fit_cell
#print axioms Checked.retainedCarbon_enclosed
end GeoLean.Carbon.R04.GeologicalStockCell

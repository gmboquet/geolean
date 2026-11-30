import GeoLean.Coupling.SourceReservoirOriginalCharge
import GeoLean.Wire.CanonicalSort

/-! Reconstruct the disjoint well forecast supports from the checked geological
or modern reservoir outputs. A well forecast is computed with no observation
inputs, merging only touching or overlapping intervals of the same quantity. -/
namespace GeoLean.Coupling.SourceReservoirWellForecast

open GeoLean.Wire

structure Band where
  lower : ℚ
  upper : ℚ
  deriving DecidableEq

structure Quantities (α : Type) where
  burial : α
  oil : α
  gas : α
  deriving DecidableEq

structure Score where
  predicted : List Band
  observed : Band
  error : Option Band
  tolerance : ℚ
  decision : String
  deriving DecidableEq

def quantities := ["burial_m", "oil_kg_c", "gas_kg_c"]
def scenarios := ["baseline", "age", "supply", "heat"]

abbrev Object := List (String × Value)

def object? : Value → Option Object
  | .object fields => some fields
  | _ => none

def text? : Value → Option String
  | .string value => if value.isEmpty then none else some value
  | _ => none

def field (row : Object) (key : String) : Option String := Fields.field? row key >>= text?

def named (row : Object) (key value : String) : Option Unit :=
  Fields.field? row key >>= Fields.literal? value

def eachQuantity (value : Value) (parse : String → Value → Option α) : Option (Quantities α) := do
  let row ← Fields.object? quantities value
  let value (key : String) := Fields.field? row key >>= parse key
  return ⟨← value "burial_m", ← value "oil_kg_c", ← value "gas_kg_c"⟩

def band? (bits : Nat) (value : Value) : Option Band := do
  let .array [a, b] := value | none
  let lower ← Fields.rational? bits a
  let upper ← Fields.rational? bits b
  guard (lower ≤ upper)
  return ⟨lower, upper⟩

private def hull (a b : Band) : Band :=
  ⟨min a.lower b.lower, max a.upper b.upper⟩

private def push (out : List Band) (piece : Band) : List Band :=
  match out with
  | [] => [piece]
  | first :: rest =>
    if piece.lower ≤ first.upper then ⟨first.lower, max piece.upper first.upper⟩ :: rest
    else piece :: out

/-- The registered interval union preserves all strict gaps, including those
between different admissible history cells. -/
def merge (bands : List Band) : List Band :=
  let ordered := Canonical.sortSteps (fun (a b : Band) =>
    decide (a.lower < b.lower ∨ (a.lower = b.lower ∧ a.upper ≤ b.upper))) bands.length bands
  (ordered.foldl push []).reverse

private def range (values : List ℚ) : Option Band := do
  let first :: rest := values | none
  return rest.foldl (fun accumulated point => hull accumulated ⟨point, point⟩) ⟨first, first⟩

private def stock (components : Object) (name : String) : Option Band := do
  let component ← Fields.field? components name >>= object?
  let band ← Fields.field? component "retained" >>= band? 8192
  guard (0 ≤ band.lower)
  return band

private def cellBands (modern : Bool) (cell : Value) : Option (Quantities Band) := do
  let row ← object? cell
  let geometry := if modern then "modern_geometry" else "vertices"
  let depth := if modern then "transported_burial_m" else "burial_m"
  let components := if modern then "modern_components" else "components"
  let values ← Fields.field? row geometry >>= Fields.array? fun vertex => do
    let fields ← object? vertex
    Fields.field? fields depth >>= Fields.rational? 8192
  let burial ← range values
  let stocks ← Fields.field? row components >>= Fields.object? ["oil_kg_c", "gas_kg_c"]
  return ⟨burial, ← stock stocks "oil_kg_c", ← stock stocks "gas_kg_c"⟩

/-- Recompute the three marginal support unions over every original cell
and all its transported or geological vertices. -/
def predict (modern : Bool) (value : Value) : Option (Quantities (List Band)) := do
  let histories ← object? value
  let pieces ← histories.mapM fun (_, history) => do
    let row ← Fields.object? ["facies_id", "cells"] history
    Fields.field? row "cells" >>= Fields.array? (cellBands modern)
  let bands := pieces.flatten
  return ⟨merge (bands.map (·.burial)), merge (bands.map (·.oil)), merge (bands.map (·.gas))⟩

/-- Require exact committed disjoint interval unions for all four scenarios.
Each scenario's result is already tied to its two receiver originals by the
finite charge predecessor. -/
def replay (charge : SourceReservoirOriginalCharge.Originals) :
    Option (List (String × Quantities (List Band))) := do
  let protocol ← object? charge.protocol.value
  let result ← object? charge.result.value
  let readout ← field protocol "readout"
  guard (readout = "modern" ∨ readout = "geological")
  named result "readout" readout
  let variants ← Fields.field? result "scenarios" >>= Fields.object? scenarios
  let forecasts ← Fields.field? result "well_predictions" >>= Fields.object? scenarios
  variants.mapM fun (scenario, value) => do
    let row ← object? value
    let forecast ← Fields.field? row "histories" >>= predict (readout == "modern")
    let reported ← Fields.field? forecasts scenario >>= fun original =>
      eachQuantity original fun _ => Fields.array? (band? 8192)
    guard (reported = forecast)
    return (scenario, forecast)

def score (predicted : List Band) (observed : Band) (tolerance : ℚ) : Score :=
  let gap (piece : Band) := max 0 (max (piece.lower - observed.upper) (observed.lower - piece.upper))
  let span (piece : Band) := max |piece.lower - observed.upper| |piece.upper - observed.lower|
  let error := predicted.foldl (fun accumulated piece =>
    let error : Band := ⟨gap piece, span piece⟩
    some (accumulated.elim error (hull error))) none
  let decision := match error with
    | none => "UNRESOLVED"
    | some bounds =>
      if bounds.upper ≤ tolerance then "WITHIN_TOLERANCE"
      else if bounds.lower > tolerance then "OUTSIDE_TOLERANCE"
      else "UNRESOLVED"
  ⟨predicted, observed, error, tolerance, decision⟩

end GeoLean.Coupling.SourceReservoirWellForecast

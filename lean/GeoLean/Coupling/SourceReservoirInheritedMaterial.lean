import GeoLean.Coupling.SourceReservoirOriginalCharge
import GeoLean.Coupling.TimeGeologyMaterialLaw

/-! Check the inherited geological source before applying any isolated supply
or heat perturbation. The original material law fixes the facies and the
burial, carbon and dry sediment amounts at the same deposited and checkpoint
ages carried by both receiver inputs. -/
namespace GeoLean.Coupling.SourceReservoirInheritedMaterial

open GeoLean.Wire
open GeoLean.Coupling.TimeGeologyReceiverInput (Original Materials Vertex)
open GeoLean.Coupling.TimeGeologyMaterialLaw (HistoricalLaw historicalLaws vertexMatches)

private abbrev Object := List (String × Value)
private def scenarios := ["baseline", "age", "supply", "heat"]

private def object? : Value → Option Object
  | .object fields => some fields
  | _ => none

private def text? : Value → Option String
  | .string value => some value
  | _ => none

private def field (row : Object) (key : String) : Option String := Fields.field? row key >>= text?

private def point? (value : Value) : Option (ℚ × ℚ) := do
  let .array [x, y] := value | none
  return (← Fields.rational? 8192 x, ← Fields.rational? 8192 y)

private def originalVertex (raw : Value) : Option Vertex := do
  let row ← Fields.object?
    ["parameters", "older_age_bp_years", "younger_age_bp_years", "duration_bp_years",
     "burial_m", "retained_carbon_kg", "retained_dry_sediment_kg"] raw
  let q (key : String) := Fields.field? row key >>= Fields.rational? 8192
  let point ← Fields.field? row "parameters" >>= point?
  let materials : Materials := ⟨← q "burial_m", ← q "retained_carbon_kg", ← q "retained_dry_sediment_kg"⟩
  return ⟨point, ← q "older_age_bp_years", ← q "younger_age_bp_years", ← q "duration_bp_years", materials, none⟩

private def checkHistory (law : HistoricalLaw) (data : Value) : Option Unit := do
  let row ← Fields.object? ["facies_id", "cells"] data
  Fields.field? row "facies_id" >>= Fields.literal? law.facies
  let cells ← Fields.field? row "cells" >>= Fields.array? object?
  for cell in cells do
    let vertices ← Fields.field? cell "vertices" >>= Fields.array? originalVertex
    guard (vertices.all (vertexMatches law none))

/-- Require every original inherited quantity before applying the registered
supply factors and stage model. This is an arithmetic correspondence under the
selected material law, source support and fit inputs. -/
def replay (charge : SourceReservoirOriginalCharge.Originals) (materials : Original) : Option Unit := do
  let _ ← SourceReservoirOriginalCharge.replay charge
  let geology ← object? charge.geology.value
  let frame ← field geology "frame"
  let sectionId ← field geology "section"
  let pin ← field geology "materials_sha256"
  let result ← object? charge.result.value
  let variants ← Fields.field? result "scenarios" >>= Fields.object? scenarios
  let histories ← variants.mapM fun (_, data) => do
    let row ← object? data
    Fields.field? row "histories" >>= object?
  let names := (histories.flatten.map Prod.fst).eraseDups
  let laws ← historicalLaws frame sectionId pin names materials
  for (name, history) in histories.flatten do
    let law ← laws.lookup name
    checkHistory law history

end GeoLean.Coupling.SourceReservoirInheritedMaterial

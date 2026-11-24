import GeoLean.Coupling.WaterCarbonSignedPrefix

/-! Decode the selected extensive donor means and use measured time-indexed
support to prepare signed nominal prefix inputs. The original selection and
geometric realization enter as host premises. -/
namespace GeoLean.Coupling.WaterCarbonDonorRates

open GeoLean.Coupling.WaterCarbonSlabWeights (Selection Slab TimeIndexedSelection CheckedTimeIndexed)
open GeoLean.Wire GeoLean.Wire.Fields
open scoped BigOperators

structure Mean where
  cell : String
  value : ℚ
  deviation : ℚ

structure CellSupport where
  cell : String
  start : ℚ
  stop : ℚ
  areaTime : ℚ
  deriving DecidableEq

structure SlabDensities where
  digest : String
  values : List (String × ℚ)
  deriving DecidableEq

structure RateReference where
  sourceSupport : List CellSupport
  slabs : List SlabDensities

def text? : Value → Option String
  | .string value => some value
  | _ => none

private def integer? : Value → Option Int
  | .integer value => some value
  | _ => none

private def period? (bits : Nat) (value : Value) : Option (ℚ × ℚ) := do
  let .array [opening, closing] := value | none
  return (← rational? bits opening, ← rational? bits closing)

private def mean? (bits : Nat) (value : Value) : Option Mean := do
  let fields ← object? ["cell", "value", "density_deviation"] value
  let cell ← field? fields "cell" >>= text?
  let mean ← field? fields "value" >>= rational? bits
  let deviation ← field? fields "density_deviation" >>= rational? bits
  guard (!cell.isEmpty ∧ 0 ≤ deviation)
  return ⟨cell, mean, deviation⟩

def matchExtensiveContext (bits : Nat) (selected : Selection)
    (fields : List (String × Value)) : Option Unit := do
  literal? "lateral-water-discharge" (← field? fields "quantity")
  literal? "time-mean-extensive-amount" (← field? fields "representation")
  let unit ← field? fields "unit" >>= array? integer?
  guard (unit = [3, 0, -1, 0, 0, 0, 0])
  let (opening, closing) ← field? fields "window" >>= period? bits
  guard (selected.knots.head? = some opening ∧ selected.knots.getLast? = some closing)

def decodeField (bits : Nat) (selected : Selection) (value : Value) : Option (List Mean) := do
  let fields ← object? ["format", "source_grid", "density_unit", "reconstruction",
    "rows", "quantity", "representation", "unit", "window"] value
  literal? "scicert-spacetime-cell-field/1" (← field? fields "format")
  literal? selected.support.donorMesh.digest (← field? fields "source_grid")
  matchExtensiveContext bits selected fields
  let densityUnit ← field? fields "density_unit" >>= array? integer?
  guard (densityUnit = [1, 0, -1, 0, 0, 0, 0])
  let reconstruction ← field? fields "reconstruction" >>= text?
  let rows ← field? fields "rows" >>= array? (mean? bits)
  guard (reconstruction = "cell-mean-with-pointwise-density-deviation" ∨
    (reconstruction = "constant-density-on-each-cell-support" ∧
      rows.all (fun row => row.deviation == 0) = true))
  return rows

def supportRow? (bits : Nat) (cell : String) (value : Value) : Option CellSupport := do
  let fields ← object? ["time_interval", "area_time"] value
  let (opening, closing) ← field? fields "time_interval" >>= period? bits
  let area ← field? fields "area_time" >>= rational? bits
  return ⟨cell, opening, closing, area⟩

private def densities? (bits : Nat) (value : Value) : Option SlabDensities := do
  let fields ← object? ["slab_sha256", "donor_density_m_s"] value
  let digest ← field? fields "slab_sha256" >>= text?
  let .object rows ← field? fields "donor_density_m_s" | none
  return ⟨digest, ← rows.mapM fun (cell, amount) => return (cell, ← rational? bits amount)⟩

def decodeReference (bits : Nat) (selected : Selection) (value : Value) : Option RateReference := do
  let fields ← object? ["format", "field_sha256", "full_geometry_sha256", "support_context_sha256",
    "source_support", "slabs"] value
  literal? "geolean-water-carbon-donor-reference/1" (← field? fields "format")
  literal? selected.support.donorField.digest (← field? fields "field_sha256")
  literal? selected.support.overlapAreas.digest (← field? fields "full_geometry_sha256")
  literal? selected.contextDigest (← field? fields "support_context_sha256")
  let .object support ← field? fields "source_support" | none
  return ⟨← support.mapM fun (cell, value) => supportRow? bits cell value,
    ← field? fields "slabs" >>= array? (densities? bits)⟩

def measuredSupport? (slabs : List Slab) (roster : Slab → List (String × ℚ))
    (cell : String) : Option CellSupport := do
  let active := slabs.filterMap fun slab =>
    (roster slab).lookup cell |>.map fun area => (slab, area)
  let first ← active.head?
  let last ← active.getLast?
  let width := (active.map (fun row => row.1.width)).sum
  let areaTime := (active.map Prod.snd).sum
  let bound : CellSupport := ⟨cell, first.1.start, last.1.stop, areaTime⟩
  -- Verify the contiguous active period of the extensive mean.
  guard (0 < width ∧ width = bound.stop - bound.start ∧ 0 < areaTime)
  return bound

def CellSupport.activeDuration (support : CellSupport) : ℚ :=
  support.stop - support.start

def CellSupport.nominalDensity (support : CellSupport) (mean : ℚ) : ℚ :=
  mean * support.activeDuration / support.areaTime

private def attachDensities? (densities : List (String × ℚ)) (slab : Slab) :
    Option (WaterCarbonSignedPrefix.Slab × SlabDensities) := do
  let rows ← slab.areas.donors.mapM fun (name, _) => do
    let density ← densities.lookup name
    return (name, density)
  if same : rows.length = slab.areas.donors.length then
    return (⟨slab.areas, fun i => (rows.get (Fin.cast same.symm i)).2⟩, ⟨slab.digest, rows⟩)
  else none

structure Reconstruction where
  support : List CellSupport
  slabs : List WaterCarbonSignedPrefix.Slab
  rates : List SlabDensities

def reconstruct (slabs : List Slab) (means : List Mean) : Option Reconstruction := do
  let names := means.map Mean.cell
  let activeNames := (slabs.flatMap (fun slab => slab.areas.donors.map Prod.fst)).eraseDups
  guard (names.Nodup ∧ names.Perm activeNames)
  let support ← means.mapM fun row => measuredSupport? slabs (fun slab => slab.areas.donors) row.cell
  let densities := (support.zip means).map fun row => (row.1.cell, row.1.nominalDensity row.2.value)
  let checked ← slabs.mapM (attachDensities? densities)
  return ⟨support, checked.map Prod.fst, checked.map Prod.snd⟩

structure Checked {geometryLimits geometryBits selected geometryRaw}
    (geometry : CheckedTimeIndexed geometryLimits geometryBits selected geometryRaw)
    (limits : Limits) (inputBits arithmeticBits : Nat) (fieldRaw referenceRaw : List UInt8) where
  means : List Mean
  reference : RateReference
  result : Reconstruction
  fieldDecoded : decodeBytes (decodeField inputBits selected.clock) fieldRaw limits = some means
  referenceDecoded : decodeBytes (decodeReference arithmeticBits selected.clock) referenceRaw limits =
    some reference
  reconstructed : reconstruct geometry.slabs means = some result
  sameSupport : result.support.Perm reference.sourceSupport
  sameRates : result.rates = reference.slabs
  balanced : WaterCarbonSignedPrefix.Checked result.slabs

def check {geometryLimits geometryBits selected geometryRaw}
    (geometry : CheckedTimeIndexed geometryLimits geometryBits selected geometryRaw)
    (limits : Limits) (inputBits arithmeticBits : Nat) (fieldRaw referenceRaw : List UInt8) :
    Option (Checked geometry limits inputBits arithmeticBits fieldRaw referenceRaw) :=
  if fieldRaw.length = selected.clock.support.donorField.bytes then
    match field : decodeBytes (decodeField inputBits selected.clock) fieldRaw limits,
      reference : decodeBytes (decodeReference arithmeticBits selected.clock) referenceRaw limits with
    | some means, some expected =>
      match derived : reconstruct geometry.slabs means with
      | none => none
      | some result =>
        if support : result.support.Perm expected.sourceSupport then
          if rates : result.rates = expected.slabs then
            (WaterCarbonSignedPrefix.check result.slabs).map fun balanced =>
              ⟨means, expected, result, field, reference, derived, support, rates, balanced⟩
          else none
        else none
    | _, _ => none
  else none

structure CheckedInput (geometryLimits : Limits) (geometryBits : Nat)
    (selected : TimeIndexedSelection) (geometryRaw : List UInt8)
    (limits : Limits) (inputBits arithmeticBits : Nat) (fieldRaw referenceRaw : List UInt8) where
  geometry : CheckedTimeIndexed geometryLimits geometryBits selected geometryRaw
  donor : Checked geometry limits inputBits arithmeticBits fieldRaw referenceRaw

def checkWithGeometry {geometryLimits geometryBits selected geometryRaw}
    (geometryResult : Option (CheckedTimeIndexed geometryLimits geometryBits selected geometryRaw))
    (limits : Limits) (inputBits arithmeticBits : Nat) (fieldRaw referenceRaw : List UInt8) :
    Option (CheckedInput geometryLimits geometryBits selected geometryRaw limits inputBits arithmeticBits
      fieldRaw referenceRaw) := do
  let geometry ← geometryResult
  let donor ← check geometry limits inputBits arithmeticBits fieldRaw referenceRaw
  return ⟨geometry, donor⟩

theorem Checked.original_field {gl gb selected gr limits inputBits arithmeticBits fieldRaw refRaw}
    {geometry : CheckedTimeIndexed gl gb selected gr}
    (admission : Checked geometry limits inputBits arithmeticBits fieldRaw refRaw) :
    ∃ value, Grammar.ByteDocument fieldRaw value ∧ Grammar.Admissible limits fieldRaw value ∧
      decodeField inputBits selected.clock value = some admission.means :=
  decodeBytes_sound admission.fieldDecoded

theorem Checked.rate_correspondence {gl gb selected gr limits inputBits arithmeticBits fieldRaw refRaw}
    {geometry : CheckedTimeIndexed gl gb selected gr}
    (admission : Checked geometry limits inputBits arithmeticBits fieldRaw refRaw) :
    reconstruct geometry.slabs admission.means = some admission.result ∧
      admission.result.support.Perm admission.reference.sourceSupport ∧
      admission.result.rates = admission.reference.slabs :=
  ⟨admission.reconstructed, admission.sameSupport, admission.sameRates⟩

theorem Checked.conserves_signed_prefix {gl gb selected gr limits inputBits arithmeticBits fieldRaw refRaw}
    {geometry : CheckedTimeIndexed gl gb selected gr}
    (admission : Checked geometry limits inputBits arithmeticBits fieldRaw refRaw)
    (cut : Fin (admission.result.slabs.length + 1)) :
    WaterCarbonSignedPrefix.mappedPrefix admission.result.slabs cut =
      WaterCarbonSignedPrefix.donorPrefix admission.result.slabs cut :=
  admission.balanced.conserves_signed_prefix cut

#print axioms Checked.original_field
#print axioms Checked.rate_correspondence
#print axioms Checked.conserves_signed_prefix

end GeoLean.Coupling.WaterCarbonDonorRates

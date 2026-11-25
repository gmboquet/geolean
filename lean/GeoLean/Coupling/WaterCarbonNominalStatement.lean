import GeoLean.Coupling.WaterCarbonMappedCheckpoints
import GeoLean.Coupling.WaterCarbonSupportStatement

/-! Match an original signed nominal statement to the exact checked projection.
The host supplies the selected archive and the measured source identities. -/
namespace GeoLean.Coupling.WaterCarbonNominalStatement

open GeoLean.Coupling.WaterCarbonMappedCheckpoints (Projection decodeProjection)
open GeoLean.Coupling.WaterCarbonStockCheckpoints (StockSelection)
open GeoLean.Coupling.WaterCarbonSupportStatement (Context contextMatches)
open GeoLean.General (SourceIndex)
open GeoLean.Wire GeoLean.Wire.Fields

def decodeStatement (inputBits arithmeticBits : Nat) (context : Context)
    (stock : StockSelection) (native : SourceIndex) (value : Value) : Option Projection := do
  let fields ← object? ["format", "role", "declaration", "publication_sha256", "proof_request_sha256",
    "link_graph_sha256", "published_approval_sha256", "candidate", "stock_configuration_sha256",
    "stock_output_sha256", "native_projection", "projection", "all_nominal_amounts_conserved"] value
  literal? "geolean-water-carbon-signed-nominal-conservation-statement/1" (← field? fields "format")
  literal? "signed_nominal_conservation" (← field? fields "role")
  literal? "WaterCarbonNominalStatementInput.checkedSignedNominalConservation" (← field? fields "declaration")
  contextMatches context fields
  literal? stock.configuration.digest (← field? fields "stock_configuration_sha256")
  literal? stock.output.digest (← field? fields "stock_output_sha256")
  let index ← field? fields "native_projection" >>= object? ["digest", "bytes"]
  literal? native.digest (← field? index "digest")
  let size ← field? index "bytes" >>= natural? native.bytes
  guard (size = native.bytes)
  let projection ← field? fields "projection" >>= decodeProjection inputBits arithmeticBits
  let .bool conserved ← field? fields "all_nominal_amounts_conserved" | none
  guard (conserved = projection.conserved)
  return projection

structure Checked (limits : Limits) (inputBits arithmeticBits : Nat) (context : Context)
    (stock : StockSelection) (native statement : SourceIndex) (raw : List UInt8)
    (expected : Option Projection) where
  projection : Projection
  size : raw.length = statement.bytes
  decoded : decodeBytes (decodeStatement inputBits arithmeticBits context stock native) raw limits = some projection
  agreement : expected = some projection

def check (limits : Limits) (inputBits arithmeticBits : Nat) (context : Context)
    (stock : StockSelection) (native statement : SourceIndex) (raw : List UInt8)
    (expected : Option Projection) :
    Option (Checked limits inputBits arithmeticBits context stock native statement raw expected) :=
  match expected with
  | none => none
  | some projection =>
    if size : raw.length = statement.bytes then
      if decoded : decodeBytes (decodeStatement inputBits arithmeticBits context stock native) raw limits = some projection then
        some ⟨projection, size, decoded, rfl⟩
      else none
    else none

theorem Checked.original_statement {limits ib ab context stock native statement raw expected}
    (result : Checked limits ib ab context stock native statement raw expected) :
    ∃ value, Grammar.ByteDocument raw value ∧ Grammar.Admissible limits raw value ∧
      decodeStatement ib ab context stock native value = some result.projection :=
  decodeBytes_sound result.decoded

theorem Checked.matches_selected_projection {limits ib ab context stock native statement raw expected}
    (result : Checked limits ib ab context stock native statement raw expected) :
    expected = some result.projection :=
  result.agreement

#print axioms Checked.original_statement
#print axioms Checked.matches_selected_projection

end GeoLean.Coupling.WaterCarbonNominalStatement

import GeoLean.Language.V1.ProviderEnumSource
import GeoLean.Language.V1.FunctionHeaderSource

/-! Check the two original logic-provider records after the checked enum.
The annotation tokens and ordered fields correspond to source spelling
and positions. This does not construct a typing or module-linking proof. -/

namespace GeoLean.Language.V1.ProviderRecordSource

open Parser
open ProviderEnumSource (PositionedProviderEnum grammarOriginalProviderEnum)
open FunctionHeaderSource (NamedAnnotation NamedParameter)

structure PositionedProviderRecord where
  location : Span
  name : String
  fields : List NamedParameter

/-- Match a bare original annotation token. Its semantic interpretation is
provided by a separate type judgment. -/
def grammarProviderAnnotation (bytes : List UInt8) (annotation : NamedAnnotation)
    (start : Cursor) : Option Cursor := do
  ensure (!keyword annotation.name)
  let (token, next) ← consume bytes start (.word annotation.name)
  ensure (annotation.location == token.location)
  pure next

/-- Match the original name and annotation, leaving the following delimiter
to the enclosing record or function declaration. -/
def grammarProviderParameter (bytes : List UInt8) (start : Cursor)
    (field : NamedParameter) : Option Cursor := do
  ensure (!keyword field.name)
  let (opening, afterName) ← consume bytes start (.word field.name)
  let (_, afterColon) ← consume bytes afterName (.symbol ":")
  let next ← grammarProviderAnnotation bytes field.annotation afterColon
  ensure (field.location == ⟨opening.location.start, field.annotation.location.finish,
    opening.location.line, opening.location.column⟩)
  pure next

private def grammarRecordField (bytes : List UInt8) (start : Cursor)
    (field : NamedParameter) : Option Cursor := do
  let afterType ← grammarProviderParameter bytes start field
  let (_, next) ← consume bytes afterType (.symbol ";")
  pure next

private def grammarProviderRecord (bytes : List UInt8) (expected : PositionedProviderRecord)
    (start : Cursor) : Option Cursor := do
  let (opening, afterRecord) ← consume bytes start (.word "record")
  let (_, afterName) ← consume bytes afterRecord (.word expected.name)
  let (_, afterOpen) ← consume bytes afterName (.symbol "{")
  let afterFields ← expected.fields.foldlM (grammarRecordField bytes) afterOpen
  let (closing, next) ← consume bytes afterFields (.symbol "}")
  ensure (expected.location == ⟨opening.location.start, closing.location.finish,
    opening.location.line, opening.location.column⟩)
  pure next

private def fieldNames (record : PositionedProviderRecord) : List (String × String) :=
  record.fields.map (fun field => (field.name, field.annotation.name))

/-- Match both records in order and leave the cursor before the provider's
function declarations. -/
def grammarOriginalProviderRecords (limits : Limits) (bytes : List UInt8)
    (relation : PositionedProviderEnum) (comparison conjunction : PositionedProviderRecord) : Option Cursor := do
  let start ← grammarOriginalProviderEnum limits bytes relation
  ensure (comparison.name == "Comparison" && conjunction.name == "Conjunction")
  ensure (fieldNames comparison == [("relation", relation.name), ("left", "Rational"), ("right", "Rational")])
  ensure (fieldNames conjunction == [("left", comparison.name), ("right", comparison.name)])
  let afterComparison ← grammarProviderRecord bytes comparison start
  grammarProviderRecord bytes conjunction afterComparison

def checkOriginalProviderRecords (limits : Limits) (bytes : List UInt8)
    (relation : PositionedProviderEnum) (comparison conjunction : PositionedProviderRecord) : Bool :=
  (grammarOriginalProviderRecords limits bytes relation comparison conjunction).isSome

end GeoLean.Language.V1.ProviderRecordSource

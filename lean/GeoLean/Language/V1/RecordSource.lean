import GeoLean.Language.V1.ImportSource

/-! Check the selected first nongeneric record declaration against the original
UTF-8 bytes. The checked projection covers ordered field declarations and their
primitive annotations. It gives no field semantics or whole-module typing. -/

namespace GeoLean.Language.V1.RecordSource

open Parser
open ImportSource (parseSourceImportPrefix)

structure PositionedRecord where
  location : Span
  name : String
  members : List Parameter
  deriving DecidableEq

private def grammarField (bytes : List UInt8) (cursor : Cursor) (field : Parameter) : Option Cursor := do
  ensure (!keyword field.name)
  let (name, afterName) ← consume bytes cursor (.word field.name)
  let (_, afterColon) ← consume bytes afterName (.symbol ":")
  let afterType ← grammarType bytes field.annotation afterColon
  ensure (field.location == ⟨name.location.start, field.annotation.span.finish,
    name.location.line, name.location.column⟩)
  let (_, afterSemicolon) ← consume bytes afterType (.symbol ";")
  pure afterSemicolon

/-- Check the exact declaration and complete ordered field roster at the first
body token after the original headers and leading imports. -/
def grammarFirstRecord (limits : Limits) (bytes : List UInt8) (record : PositionedRecord) : Option Cursor := do
  let (source, start) ← parseSourceImportPrefix limits bytes
  ensure (record.location.start == source.bodyStart && !keyword record.name)
  let (opening, afterRecord) ← consume bytes start (.word "record")
  let (_, afterName) ← consume bytes afterRecord (.word record.name)
  let (_, afterBrace) ← consume bytes afterName (.symbol "{")
  let afterFields ← record.members.foldlM (grammarField bytes) afterBrace
  let (closing, afterClose) ← consume bytes afterFields (.symbol "}")
  ensure (record.location == ⟨opening.location.start, closing.location.finish,
    opening.location.line, opening.location.column⟩)
  pure afterClose

/-- The comparison consumes every field and the closing brace in the original
source. An unlisted field or reordered field cannot be hidden by the input. -/
def checkOriginalFirstRecord (limits : Limits) (bytes : List UInt8) (record : PositionedRecord) : Bool :=
  (grammarFirstRecord limits bytes record).isSome

end GeoLean.Language.V1.RecordSource

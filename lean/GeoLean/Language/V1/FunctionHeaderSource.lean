import GeoLean.Language.V1.RecordSource

/-! Match one nongeneric function header after the first checked record.
The parameter and result name that local record. The function body and its
typing remain outside this correspondence check. -/

namespace GeoLean.Language.V1.FunctionHeaderSource

open Parser
open RecordSource (PositionedRecord grammarFirstRecord)

structure NamedAnnotation where
  location : Span
  name : String
  deriving DecidableEq

structure NamedParameter where
  location : Span
  name : String
  annotation : NamedAnnotation
  deriving DecidableEq

structure PositionedFunctionHeader where
  location : Span
  name : String
  parameter : NamedParameter
  result : NamedAnnotation
  deriving DecidableEq

private def grammarRecordAnnotation (bytes : List UInt8) (record : PositionedRecord)
    (annotation : NamedAnnotation) (cursor : Cursor) : Option Cursor := do
  ensure (annotation.name == record.name)
  let (token, next) ← consume bytes cursor (.word annotation.name)
  ensure (token.location == annotation.location)
  pure next

/-- Check the next original function's single parameter, named result and body
opening. Neither a substituted type nor a second parameter can be hidden. -/
def grammarFollowingFunctionHeader (limits : Limits) (bytes : List UInt8)
    (record : PositionedRecord) (header : PositionedFunctionHeader) : Option Cursor := do
  let start ← grammarFirstRecord limits bytes record
  ensure (!keyword header.name && !keyword header.parameter.name)
  let (opening, afterFn) ← consume bytes start (.word "fn")
  let (_, afterName) ← consume bytes afterFn (.word header.name)
  let (_, afterParen) ← consume bytes afterName (.symbol "(")
  let (parameter, afterParameter) ← consume bytes afterParen (.word header.parameter.name)
  let (_, afterColon) ← consume bytes afterParameter (.symbol ":")
  let annotationEnd ← grammarRecordAnnotation bytes record header.parameter.annotation afterColon
  ensure (header.parameter.location == ⟨parameter.location.start, header.parameter.annotation.location.finish,
    parameter.location.line, parameter.location.column⟩)
  let (_, afterClose) ← consume bytes annotationEnd (.symbol ")")
  let (_, afterArrow) ← consume bytes afterClose (.symbol "->")
  let resultEnd ← grammarRecordAnnotation bytes record header.result afterArrow
  let (_, afterBodyOpen) ← consume bytes resultEnd (.symbol "{")
  ensure (header.location == ⟨opening.location.start, header.result.location.finish,
    opening.location.line, opening.location.column⟩)
  pure afterBodyOpen

def checkOriginalFollowingFunctionHeader (limits : Limits) (bytes : List UInt8)
    (record : PositionedRecord) (header : PositionedFunctionHeader) : Bool :=
  (grammarFollowingFunctionHeader limits bytes record header).isSome

end GeoLean.Language.V1.FunctionHeaderSource

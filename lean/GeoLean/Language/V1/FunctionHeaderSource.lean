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

/-- Consume a function declaration through its arrow, checking the single
parameter's original local-record annotation and full position. -/
def grammarFunctionPrefix (bytes : List UInt8) (record : PositionedRecord) (name : String)
    (parameter : NamedParameter) (start : Cursor) : Option (Token × Cursor) := do
  ensure (!keyword name && !keyword parameter.name)
  let (opening, afterFn) ← consume bytes start (.word "fn")
  let (_, afterName) ← consume bytes afterFn (.word name)
  let (_, afterParen) ← consume bytes afterName (.symbol "(")
  let (parameterToken, afterParameter) ← consume bytes afterParen (.word parameter.name)
  let (_, afterColon) ← consume bytes afterParameter (.symbol ":")
  let annotationEnd ← grammarRecordAnnotation bytes record parameter.annotation afterColon
  ensure (parameter.location == ⟨parameterToken.location.start, parameter.annotation.location.finish,
    parameterToken.location.line, parameterToken.location.column⟩)
  let (_, afterClose) ← consume bytes annotationEnd (.symbol ")")
  let (_, afterArrow) ← consume bytes afterClose (.symbol "->")
  pure (opening, afterArrow)

/-- Check the next original function's single parameter, named result and body
opening. Neither a substituted type nor a second parameter can be hidden. -/
def grammarFollowingFunctionHeader (limits : Limits) (bytes : List UInt8)
    (record : PositionedRecord) (header : PositionedFunctionHeader) : Option Cursor := do
  let start ← grammarFirstRecord limits bytes record
  let (opening, afterArrow) ← grammarFunctionPrefix bytes record header.name header.parameter start
  let resultEnd ← grammarRecordAnnotation bytes record header.result afterArrow
  let (_, afterBodyOpen) ← consume bytes resultEnd (.symbol "{")
  ensure (header.location == ⟨opening.location.start, header.result.location.finish,
    opening.location.line, opening.location.column⟩)
  pure afterBodyOpen

def checkOriginalFollowingFunctionHeader (limits : Limits) (bytes : List UInt8)
    (record : PositionedRecord) (header : PositionedFunctionHeader) : Bool :=
  (grammarFollowingFunctionHeader limits bytes record header).isSome

end GeoLean.Language.V1.FunctionHeaderSource

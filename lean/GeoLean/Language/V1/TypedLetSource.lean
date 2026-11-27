import GeoLean.Language.V1.SecondFunctionSource

/-! Match the next typed record binding after the two checked functions.
This checks syntax, including the local record name annotation and ordered
fields of the value. It does not establish type inference or value semantics. -/

namespace GeoLean.Language.V1.TypedLetSource

open Parser
open RecordSource (PositionedRecord)
open FunctionHeaderSource (NamedAnnotation PositionedFunctionHeader grammarRecordAnnotation)
open FunctionBodySource (PositionedFunctionBody grammarPositionedExpression)
open SecondFunctionSource (grammarOriginalSecondFunction)

structure PositionedTypedLet where
  location : Span
  name : String
  annotation : NamedAnnotation
  value : Expr

/-- Consume the exact typed binding immediately after the checked functions. -/
def grammarOriginalFirstTypedLet (limits : Limits) (bytes : List UInt8)
    (record : PositionedRecord) (firstHeader : PositionedFunctionHeader)
    (firstBody : PositionedFunctionBody) (secondHeader : PositionedFunctionHeader)
    (secondBody : PositionedFunctionBody) (binding : PositionedTypedLet) : Option Cursor := do
  let start ← grammarOriginalSecondFunction limits bytes record firstHeader firstBody secondHeader secondBody
  ensure (!keyword binding.name)
  let (opening, afterLet) ← consume bytes start (.word "let")
  let (_, afterName) ← consume bytes afterLet (.word binding.name)
  let (_, afterColon) ← consume bytes afterName (.symbol ":")
  let afterAnnotation ← grammarRecordAnnotation bytes record binding.annotation afterColon
  let (_, afterEquals) ← consume bytes afterAnnotation (.symbol "=")
  let (expression, afterValue) ← grammarPositionedExpression limits bytes 0 binding.value afterEquals
  let .record .. := expression | none
  let (semicolon, next) ← consume bytes afterValue (.symbol ";")
  ensure (binding.location == ⟨opening.location.start, semicolon.location.finish,
    opening.location.line, opening.location.column⟩)
  pure next

def checkOriginalFirstTypedLet (limits : Limits) (bytes : List UInt8)
    (record : PositionedRecord) (firstHeader : PositionedFunctionHeader)
    (firstBody : PositionedFunctionBody) (secondHeader : PositionedFunctionHeader)
    (secondBody : PositionedFunctionBody) (binding : PositionedTypedLet) : Bool :=
  (grammarOriginalFirstTypedLet limits bytes record firstHeader firstBody secondHeader secondBody binding).isSome

end GeoLean.Language.V1.TypedLetSource

import GeoLean.Language.V1.TypedLetSource

/-! Match the unannotated call binding immediately after the typed record
binding. Correspondence covers the literal callee and argument identifiers,
their positions, and the delimiters. Name resolution and typing remain open. -/

namespace GeoLean.Language.V1.CallLetSource

open Parser
open RecordSource (PositionedRecord)
open FunctionHeaderSource (PositionedFunctionHeader)
open FunctionBodySource (PositionedFunctionBody grammarPositionedExpression)
open TypedLetSource (PositionedTypedLet grammarOriginalFirstTypedLet)

structure PositionedUntypedLet where
  location : Span
  name : String
  value : Expr

/-- Check an unannotated binding and return the observed expression and the
cursor immediately after the original semicolon. -/
def grammarUntypedLet (limits : Limits) (bytes : List UInt8)
    (binding : PositionedUntypedLet) (start : Cursor) : Option (Expr × Cursor) := do
  ensure (!keyword binding.name)
  let (opening, afterLet) ← consume bytes start (.word "let")
  let (_, afterName) ← consume bytes afterLet (.word binding.name)
  let (_, afterEquals) ← consume bytes afterName (.symbol "=")
  let (expression, afterValue) ← grammarPositionedExpression limits bytes 0 binding.value afterEquals
  let (semicolon, next) ← consume bytes afterValue (.symbol ";")
  ensure (binding.location == ⟨opening.location.start, semicolon.location.finish,
    opening.location.line, opening.location.column⟩)
  pure (expression, next)

/-- Check that the next original binding has an identifier call with one
positional identifier argument. -/
def grammarOriginalCallLet (limits : Limits) (bytes : List UInt8)
    (record : PositionedRecord) (firstHeader : PositionedFunctionHeader)
    (firstBody : PositionedFunctionBody) (secondHeader : PositionedFunctionHeader)
    (secondBody : PositionedFunctionBody) (typedBinding : PositionedTypedLet)
    (binding : PositionedUntypedLet) : Option Cursor := do
  let start ← grammarOriginalFirstTypedLet limits bytes record firstHeader firstBody secondHeader secondBody
    typedBinding
  let (expression, next) ← grammarUntypedLet limits bytes binding start
  let .call _ (.name _ _) [_] [none] [.name _ _] := expression | none
  pure next

def checkOriginalCallLet (limits : Limits) (bytes : List UInt8)
    (record : PositionedRecord) (firstHeader : PositionedFunctionHeader)
    (firstBody : PositionedFunctionBody) (secondHeader : PositionedFunctionHeader)
    (secondBody : PositionedFunctionBody) (typedBinding : PositionedTypedLet)
    (binding : PositionedUntypedLet) : Bool :=
  (grammarOriginalCallLet limits bytes record firstHeader firstBody secondHeader secondBody typedBinding
    binding).isSome

end GeoLean.Language.V1.CallLetSource

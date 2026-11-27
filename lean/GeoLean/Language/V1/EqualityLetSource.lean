import GeoLean.Language.V1.CallLetSource

/-! Check the original equality binding immediately after the transformed
call. This establishes the positioned source syntax of the comparison, not
the truth of the equality, name resolution or typing. -/

namespace GeoLean.Language.V1.EqualityLetSource

open Parser
open RecordSource (PositionedRecord)
open FunctionHeaderSource (PositionedFunctionHeader)
open FunctionBodySource (PositionedFunctionBody)
open TypedLetSource (PositionedTypedLet)
open CallLetSource (PositionedUntypedLet grammarOriginalCallLet grammarUntypedLet)

private def isPositionalIdentifierCall : Expr → Bool
  | .call _ (.name _ _) [_] [none] [.name _ _] => true
  | _ => false

/-- Match the adjacent unannotated let, with an equality between two
identifier calls with one positional identifier argument each. -/
def grammarOriginalEqualityLet (limits : Limits) (bytes : List UInt8)
    (record : PositionedRecord) (firstHeader : PositionedFunctionHeader)
    (firstBody : PositionedFunctionBody) (secondHeader : PositionedFunctionHeader)
    (secondBody : PositionedFunctionBody) (typedBinding : PositionedTypedLet)
    (callBinding equalityBinding : PositionedUntypedLet) : Option Cursor := do
  let start ← grammarOriginalCallLet limits bytes record firstHeader firstBody secondHeader secondBody
    typedBinding callBinding
  let (expression, next) ← grammarUntypedLet limits bytes equalityBinding start
  let .binary _ "==" left right := expression | none
  ensure (isPositionalIdentifierCall left && isPositionalIdentifierCall right)
  pure next

def checkOriginalEqualityLet (limits : Limits) (bytes : List UInt8)
    (record : PositionedRecord) (firstHeader : PositionedFunctionHeader)
    (firstBody : PositionedFunctionBody) (secondHeader : PositionedFunctionHeader)
    (secondBody : PositionedFunctionBody) (typedBinding : PositionedTypedLet)
    (callBinding equalityBinding : PositionedUntypedLet) : Bool :=
  (grammarOriginalEqualityLet limits bytes record firstHeader firstBody secondHeader secondBody typedBinding
    callBinding equalityBinding).isSome

end GeoLean.Language.V1.EqualityLetSource

import GeoLean.Language.V1.EqualityLetSource

/-! Check the original conjunction immediately after the equality binding.
The check matches the source positions of both ordered comparisons. It
does not establish their truth, the field types or name resolution. -/

namespace GeoLean.Language.V1.ConjunctionLetSource

open Parser
open RecordSource (PositionedRecord)
open FunctionHeaderSource (PositionedFunctionHeader)
open FunctionBodySource (PositionedFunctionBody)
open TypedLetSource (PositionedTypedLet)
open CallLetSource (PositionedUntypedLet grammarUntypedLet)
open EqualityLetSource (grammarOriginalEqualityLet)

/-- Match the adjacent unannotated let whose original conjunction compares
the time field of each named value with zero. -/
def grammarOriginalConjunctionLet (limits : Limits) (bytes : List UInt8)
    (record : PositionedRecord) (firstHeader : PositionedFunctionHeader)
    (firstBody : PositionedFunctionBody) (secondHeader : PositionedFunctionHeader)
    (secondBody : PositionedFunctionBody) (typedBinding : PositionedTypedLet)
    (callBinding equalityBinding conjunctionBinding : PositionedUntypedLet) : Option Cursor := do
  let start ← grammarOriginalEqualityLet limits bytes record firstHeader firstBody secondHeader secondBody
    typedBinding callBinding equalityBinding
  let (expression, next) ← grammarUntypedLet limits bytes conjunctionBinding start
  let .binary _ "and"
    (.binary _ ">" (.field _ (.name _ _) "time") (.number _ "0"))
    (.binary _ "<" (.field _ (.name _ _) "time") (.number _ "0")) := expression | none
  pure next

def checkOriginalConjunctionLet (limits : Limits) (bytes : List UInt8)
    (record : PositionedRecord) (firstHeader : PositionedFunctionHeader)
    (firstBody : PositionedFunctionBody) (secondHeader : PositionedFunctionHeader)
    (secondBody : PositionedFunctionBody) (typedBinding : PositionedTypedLet)
    (callBinding equalityBinding conjunctionBinding : PositionedUntypedLet) : Bool :=
  (grammarOriginalConjunctionLet limits bytes record firstHeader firstBody secondHeader secondBody
    typedBinding callBinding equalityBinding conjunctionBinding).isSome

end GeoLean.Language.V1.ConjunctionLetSource

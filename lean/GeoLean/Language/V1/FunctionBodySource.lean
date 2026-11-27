import GeoLean.Language.V1.FunctionHeaderSource

/-! Match the original return record of the function after the first record.
The independent grammar checks the original bytes, including parentheses and
operator tokens. The parse determines precedence and projects away group
nodes in the same positioned representation as the supplied return tree. -/

namespace GeoLean.Language.V1.FunctionBodySource

open Parser
open RecordSource (PositionedRecord)
open FunctionHeaderSource (PositionedFunctionHeader grammarFollowingFunctionHeader)

structure PositionedFunctionBody where
  declaration : Span
  statement : ReturnStatement

/-- Continue at the checked opening brace and match a single return record.
This checks source correspondence of the return tree without assigning types
or resolving field names. -/
def grammarFollowingFunctionBody (limits : Limits) (bytes : List UInt8)
    (record : PositionedRecord) (header : PositionedFunctionHeader)
    (expected : PositionedFunctionBody) : Option Cursor := do
  let bodyStart ← grammarFollowingFunctionHeader limits bytes record header
  let (returnToken, expressionStart) ← consume bytes bodyStart (.word "return")
  ensure (1 < limits.maxDepth)
  let fuel := parserFuel expressionStart.tokens
  let (expression, parseRemainder) ← parseExpression limits fuel 1 expressionStart.tokens
  let .record .. := expression | none
  let expressionEnd ← grammarExpr bytes fuel expression expressionStart
  ensure (decide (expressionEnd.tokens = parseRemainder))
  ensure (decide (eraseGroups expression = expected.statement.value))
  let (semicolon, afterSemicolon) ← consume bytes expressionEnd (.symbol ";")
  let (closing, afterBody) ← consume bytes afterSemicolon (.symbol "}")
  ensure (expected.statement.location == ⟨returnToken.location.start, semicolon.location.finish,
    returnToken.location.line, returnToken.location.column⟩)
  ensure (expected.declaration == ⟨header.location.start, closing.location.finish,
    header.location.line, header.location.column⟩)
  pure afterBody

def checkOriginalFollowingFunctionBody (limits : Limits) (bytes : List UInt8)
    (record : PositionedRecord) (header : PositionedFunctionHeader)
    (expected : PositionedFunctionBody) : Bool :=
  (grammarFollowingFunctionBody limits bytes record header expected).isSome

end GeoLean.Language.V1.FunctionBodySource

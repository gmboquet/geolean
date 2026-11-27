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

/-- Parse the original precedence tree and check its tokens independently.
Compare with the exported positioned projection after erasing group nodes. -/
def grammarPositionedExpression (limits : Limits) (bytes : List UInt8) (depth : Nat)
    (expected : Expr) (start : Cursor) : Option (Expr × Cursor) := do
  let fuel := parserFuel start.tokens
  let (expression, parseRemainder) ← parseExpression limits fuel depth start.tokens
  let finish ← grammarExpr bytes fuel expression start
  ensure (decide (finish.tokens = parseRemainder))
  ensure (decide (eraseGroups expression = expected))
  pure (expression, finish)

/-- Check a positioned return and the body's closing delimiter. The caller
supplies the admitted expression form and its already checked header. -/
def grammarFunctionReturn (limits : Limits) (bytes : List UInt8) (headerLocation : Span)
    (expected : PositionedFunctionBody) (acceptExpression : Expr → Bool)
    (bodyStart : Cursor) : Option Cursor := do
  let (returnToken, expressionStart) ← consume bytes bodyStart (.word "return")
  ensure (1 < limits.maxDepth)
  let (expression, expressionEnd) ←
    grammarPositionedExpression limits bytes 1 expected.statement.value expressionStart
  ensure (acceptExpression expression)
  let (semicolon, afterSemicolon) ← consume bytes expressionEnd (.symbol ";")
  let (closing, afterBody) ← consume bytes afterSemicolon (.symbol "}")
  ensure (expected.statement.location == ⟨returnToken.location.start, semicolon.location.finish,
    returnToken.location.line, returnToken.location.column⟩)
  ensure (expected.declaration == ⟨headerLocation.start, closing.location.finish,
    headerLocation.line, headerLocation.column⟩)
  pure afterBody

/-- Continue at the checked opening brace and match a single return record.
This checks source correspondence of the return tree without assigning types
or resolving field names. -/
def grammarFollowingFunctionBody (limits : Limits) (bytes : List UInt8)
    (record : PositionedRecord) (header : PositionedFunctionHeader)
    (expected : PositionedFunctionBody) : Option Cursor := do
  let bodyStart ← grammarFollowingFunctionHeader limits bytes record header
  grammarFunctionReturn limits bytes header.location expected
    (fun expression => match expression with | .record .. => true | _ => false) bodyStart

def checkOriginalFollowingFunctionBody (limits : Limits) (bytes : List UInt8)
    (record : PositionedRecord) (header : PositionedFunctionHeader)
    (expected : PositionedFunctionBody) : Bool :=
  (grammarFollowingFunctionBody limits bytes record header expected).isSome

end GeoLean.Language.V1.FunctionBodySource

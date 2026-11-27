import GeoLean.Language.V1.FunctionHeaderSource
import GeoLean.Language.V1.CompilerNative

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

structure OwnerFunctionTyping where
  functionName : String
  parameterType : String
  returnType : String
  deriving DecidableEq

private def arithmeticOperator : String → Option CompilerNative.BinaryOp
  | "+" => some .add
  | "-" => some .sub
  | "*" => some .mul
  | "/" => some .div
  | "^" => some .power
  | _ => none

/-- Admit the exact unsigned digit spelling used by the owner fragment. -/
def ownerUnsignedDigits (limits : Limits) (text : String) : Option (List UInt8) := do
  let digits := utf8Bytes text
  ensure (validUnsigned digits && digits.length ≤ limits.maxNumericDigits)
  return digits

/-- Lower only the exact scalar arithmetic used by the owner return bodies.
The admitted field references are flattened to the source schema's names
after checking the receiver. The native scalar checker supplies the types. -/
private def lowerOwnerArithmetic (limits : Limits) (parameter : String) :
    Nat → Expr → Option CompilerNative.Expr
  | fuel + 1, .binary _ spelling left right => do
    let operator ← arithmeticOperator spelling
    let left ← lowerOwnerArithmetic limits parameter fuel left
    let right ← lowerOwnerArithmetic limits parameter fuel right
    return .binary operator left right
  | _ + 1, .number _ text =>
    (ownerUnsignedDigits limits text).map CompilerNative.Expr.number
  | _ + 1, .field _ (.name _ owner) member => do
    ensure (owner == parameter)
    return .name (utf8Bytes member)
  | _, _ => none

/-- Select the two ordered Rational fields of the bounded owner schema. -/
def ownerRationalFields (record : PositionedRecord) : Option (List String) := do
  let fields ← record.members.mapM (fun field => do
    let .primitive _ "Rational" := field.annotation | none
    return field.name)
  ensure (record.name == "Separation" && fields == ["time", "space"])
  return fields

/-- Derive the result of a named-record or scalar return under the original
owner schema. Numeric literals retain their exact source digits. The
arithmetic check is a typing judgment with no evaluation premise. -/
def deriveOwnerFunctionReturn (limits : Limits) (record : PositionedRecord)
    (header : PositionedFunctionHeader) (body : PositionedFunctionBody) : Option OwnerFunctionTyping := do
  let schema ← ownerRationalFields record
  ensure (header.parameter.annotation.name == record.name)
  let fields : List (List UInt8 × CompilerNative.Ty) :=
    schema.map (fun name => (utf8Bytes name, .rational))
  let infer (expression : Expr) := do
    let scalar ← lowerOwnerArithmetic limits header.parameter.name limits.maxDepth expression
    CompilerNative.inferIn fields scalar
  let result ← match body.statement.value with
    | .record _ locations names values => do
      ensure (names == schema && locations.length == names.length)
      let inferred ← values.mapM infer
      ensure (inferred == [.rational, .rational])
      pure record.name
    | expression => do
      let .rational ← infer expression | none
      pure "Rational"
  ensure (result == header.result.name)
  return ⟨header.name, header.parameter.annotation.name, result⟩

end GeoLean.Language.V1.FunctionBodySource

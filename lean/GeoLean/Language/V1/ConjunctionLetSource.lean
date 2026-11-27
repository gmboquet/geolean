import GeoLean.Language.V1.EqualityLetSource

/-! Check the original conjunction immediately after the equality binding.
The check matches the source positions of both ordered comparisons. It
does not establish their truth, the field types or name resolution. -/

namespace GeoLean.Language.V1.ConjunctionLetSource

open Parser
open RecordSource (PositionedRecord)
open FunctionHeaderSource (PositionedFunctionHeader)
open FunctionBodySource (PositionedFunctionBody OwnerFunctionTyping deriveOwnerFunctionReturn
  ownerRationalFields ownerUnsignedDigits)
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

private abbrev BindingTypes := List (String × String)

private def inferLiteral (limits : Limits) : Expr → Option CompilerNative.Ty
  | .number _ text => do
    let digits ← ownerUnsignedDigits limits text
    CompilerNative.infer (.number digits)
  | _ => none

private def localCall (functions : List OwnerFunctionTyping) (scope : BindingTypes)
    (callee expectedArgument : String) : Expr → Option String
  | .call _ (.name _ target) [_] [none] [.name _ argument] => do
    ensure (target == callee && argument == expectedArgument && (scope.lookup target).isNone)
    let signature ← functions.find? (fun declared => declared.functionName == target)
    let actual ← scope.lookup argument
    ensure (actual == signature.parameterType)
    return signature.returnType
  | _ => none

private def bind (functions : List OwnerFunctionTyping) (scope : BindingTypes)
    (name type : String) : Option BindingTypes := do
  ensure ((scope.lookup name).isNone && !functions.any (fun fn => fn.functionName == name))
  return scope ++ [(name, type)]

private def orderedComparison (limits : Limits) (scope : BindingTypes) (schema : List String)
    (recordName receiver spelling : String) : Expr → Option CompilerNative.Ty
  | .binary _ operator (.field _ (.name _ subject) member) literal => do
    ensure (operator == spelling && subject == receiver && schema.contains member)
    ensure (scope.lookup subject == some recordName)
    let bound ← inferLiteral limits literal
    let _ ← CompilerNative.numericJoin .rational bound
    return .boolean
  | _ => none

/-- Derive the four bounded owner binding types in lexical order. Each call
and field reference resolves only against the signatures and bindings already
in scope. Integer field initializers widen in the named Rational schema. -/
def deriveOwnerBindingTypes (limits : Limits) (record : PositionedRecord)
    (functions : List OwnerFunctionTyping) (original : PositionedTypedLet)
    (transformed invariant ordering : PositionedUntypedLet) : Option (List (String × String)) := do
  let schema ← ownerRationalFields record
  let .record _ locations names values := original.value | none
  ensure (original.annotation.name == record.name && names == schema &&
    locations.length == schema.length && values.length == schema.length)
  let inferred ← values.mapM (inferLiteral limits)
  ensure (inferred.all (fun ty => CompilerNative.numericJoin ty .rational == some .rational))
  let scope ← bind functions [] original.name record.name
  let transformedType ← localCall functions scope "boost" original.name transformed.value
  ensure (transformedType == record.name)
  let scope ← bind functions scope transformed.name transformedType
  let .binary _ "==" before after := invariant.value | none
  let beforeType ← localCall functions scope "interval_value" original.name before
  let afterType ← localCall functions scope "interval_value" transformed.name after
  ensure (beforeType == "Rational" && afterType == beforeType)
  let scope ← bind functions scope invariant.name "Bool"
  let .binary _ "and" opening closing := ordering.value | none
  let .boolean ← orderedComparison limits scope schema record.name original.name ">" opening | none
  let .boolean ← orderedComparison limits scope schema record.name transformed.name "<" closing | none
  bind functions scope ordering.name "Bool"

/-- Check one original source prefix, deriving both function signatures and
the types of the four consecutive bindings from its exact positioned terms. -/
def deriveOriginalOwnerBindingTypes (limits : Limits) (bytes : List UInt8)
    (record : PositionedRecord) (firstHeader : PositionedFunctionHeader)
    (firstBody : PositionedFunctionBody) (secondHeader : PositionedFunctionHeader)
    (secondBody : PositionedFunctionBody) (original : PositionedTypedLet)
    (transformed invariant ordering : PositionedUntypedLet) :
    Option (List (String × String)) := do
  let _ ← grammarOriginalConjunctionLet limits bytes record firstHeader firstBody secondHeader secondBody
    original transformed invariant ordering
  let first ← deriveOwnerFunctionReturn limits record firstHeader firstBody
  let second ← deriveOwnerFunctionReturn limits record secondHeader secondBody
  deriveOwnerBindingTypes limits record [first, second] original transformed invariant ordering

end GeoLean.Language.V1.ConjunctionLetSource

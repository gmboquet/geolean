import GeoLean.Language.V1.ProviderRecordSource
import GeoLean.Language.V1.FunctionBodySource

/-! Check the original provider's three functions and final source boundary.
Constructor spelling, argument order and annotation positions are syntax.
Typing and provider-to-owner linking remain separate judgments. -/

namespace GeoLean.Language.V1.ProviderFunctionSource

open Parser
open FunctionHeaderSource (NamedAnnotation NamedParameter)
open FunctionBodySource (PositionedFunctionBody grammarFunctionReturn)
open ProviderEnumSource (PositionedProviderEnum)
open ProviderRecordSource
  (PositionedProviderRecord grammarOriginalProviderRecords grammarProviderAnnotation grammarProviderParameter)

structure PositionedProviderFunction where
  location : Span
  name : String
  parameters : List NamedParameter
  result : NamedAnnotation
  body : PositionedFunctionBody

private def grammarProviderFunction (limits : Limits) (bytes : List UInt8)
    (expected : PositionedProviderFunction) (returnShape : Expr → Bool) (start : Cursor) :
    Option Cursor := do
  let [left, right] := expected.parameters | none
  let (opening, afterFn) ← consume bytes start (.word "fn")
  let (_, afterName) ← consume bytes afterFn (.word expected.name)
  let (_, afterOpen) ← consume bytes afterName (.symbol "(")
  let afterLeft ← grammarProviderParameter bytes afterOpen left
  let (_, afterComma) ← consume bytes afterLeft (.symbol ",")
  let afterRight ← grammarProviderParameter bytes afterComma right
  let (_, afterClose) ← consume bytes afterRight (.symbol ")")
  let (_, afterArrow) ← consume bytes afterClose (.symbol "->")
  let afterResult ← grammarProviderAnnotation bytes expected.result afterArrow
  let (_, afterBrace) ← consume bytes afterResult (.symbol "{")
  ensure (expected.location == ⟨opening.location.start, expected.result.location.finish,
    opening.location.line, opening.location.column⟩)
  grammarFunctionReturn limits bytes expected.location expected.body returnShape afterBrace

private def matchesSignature (declaration : PositionedProviderFunction) (name input output : String) : Bool :=
  declaration.name == name && declaration.result.name == output &&
    (declaration.parameters.map (fun param => (param.name, param.annotation.name))) ==
      [("left", input), ("right", input)]

private def comparisonReturn (relation comparison selected : String) : Expr → Bool
  | .call _ (.name _ constructor) [_, _, _] [none, none, none]
      [.field _ (.name _ owner) member, .name _ "left", .name _ "right"] =>
    constructor == comparison && owner == relation && member == selected
  | _ => false

private def conjunctionReturn (conjunction : String) : Expr → Bool
  | .call _ (.name _ constructor) [_, _] [none, none] [.name _ "left", .name _ "right"] =>
    constructor == conjunction
  | _ => false

/-- Match the consecutive functions headed by equal, less and the contextual
function name and. Consume the final trivia and exact EOF. -/
def grammarOriginalProviderFunctions (limits : Limits) (bytes : List UInt8)
    (relation : PositionedProviderEnum) (comparison conjunction : PositionedProviderRecord)
    (functions : List PositionedProviderFunction) : Option Cursor := do
  let start ← grammarOriginalProviderRecords limits bytes relation comparison conjunction
  let [equal, less, conjunctionFunction] := functions | none
  ensure (matchesSignature equal "equal" "Rational" comparison.name)
  ensure (matchesSignature less "less" "Rational" comparison.name)
  ensure (matchesSignature conjunctionFunction "and" comparison.name conjunction.name)
  let afterEqual ← grammarProviderFunction limits bytes equal
    (comparisonReturn relation.name comparison.name "Equal") start
  let afterLess ← grammarProviderFunction limits bytes less
    (comparisonReturn relation.name comparison.name "Less") afterEqual
  let finish ← grammarProviderFunction limits bytes conjunctionFunction (conjunctionReturn conjunction.name) afterLess
  let (eof, tail) ← consume bytes finish .eof
  ensure (eof.location.start == bytes.length && tail.tokens.isEmpty)
  pure tail

def checkOriginalProviderFunctions (limits : Limits) (bytes : List UInt8)
    (relation : PositionedProviderEnum) (comparison conjunction : PositionedProviderRecord)
    (functions : List PositionedProviderFunction) : Bool :=
  (grammarOriginalProviderFunctions limits bytes relation comparison conjunction functions).isSome

end GeoLean.Language.V1.ProviderFunctionSource

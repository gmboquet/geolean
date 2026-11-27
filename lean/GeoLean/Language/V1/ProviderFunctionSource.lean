import GeoLean.Language.V1.ProviderRecordSource
import GeoLean.Language.V1.FunctionBodySource
import GeoLean.Language.V1.ClaimSource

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

/-! Match the provider projection to the original declarations before using
the existing module resolver for the three source-qualified claim calls. -/

open ModulesNative (ModuleNode Symbol baseLinkedName graphNodesValid resolveExport)
open ImportSource (checkOriginalImports)
open EvidenceInputSource (PositionedEvidenceInput PositionedRelativityPrefix)
open ClaimSource (PositionedScientificBlock grammarOriginalClaim)

structure PositionedLogicProvider where
  relation : PositionedProviderEnum
  comparison : PositionedProviderRecord
  conjunction : PositionedProviderRecord
  functions : List PositionedProviderFunction

private def originalSymbol (provider : ModuleNode) (name kind : String) (span : Span) : Symbol :=
  let row : Symbol := ⟨provider.name, provider.version, provider.sourceSha256, name, "", kind,
    span.start, span.finish, span.line, span.column⟩
  { row with linkedName := baseLinkedName row }

private def originalProviderSymbols (provider : ModuleNode) (source : PositionedLogicProvider) : List Symbol :=
  [originalSymbol provider source.relation.name "enum" source.relation.location,
   originalSymbol provider source.comparison.name "record" source.comparison.location,
   originalSymbol provider source.conjunction.name "record" source.conjunction.location] ++
    source.functions.map (fun fn => originalSymbol provider fn.name "function" fn.body.declaration)

private def qualifiedCall : Expr → Option (String × String)
  | .call _ (.field _ (.name _ qualifier) exported) _ _ _ => some (qualifier, exported)
  | _ => none

/-- Bind the checked provider's complete symbol roster to the selected table,
then resolve the three original claim calls through the checked owner import.
The byte-to-digest association is supplied by the host. -/
def resolveOriginalProviderClaim (limits : Limits) (providerBytes ownerBytes : List UInt8)
    (nodes : List ModuleNode) (source : PositionedLogicProvider)
    (earlier : PositionedRelativityPrefix) (inputs : List PositionedEvidenceInput)
    (claim : PositionedScientificBlock) : Option (List String) := do
  let [provider, owner] := nodes | none
  ensure (provider.sourceBytes == providerBytes.length && owner.sourceBytes == ownerBytes.length)
  ensure (graphNodesValid nodes)
  let _ ← grammarOriginalProviderFunctions limits providerBytes source.relation source.comparison
    source.conjunction source.functions
  let .ok _ := checkOriginalImports limits providerBytes nodes 0 | none
  let .ok _ := checkOriginalImports limits ownerBytes nodes 1 | none
  let _ ← grammarOriginalClaim limits ownerBytes earlier inputs claim
  ensure (provider.symbols == originalProviderSymbols provider source)
  let statement ← claim.members[2]?
  let .call _ _ [_, _] [none, none] [comparison, ordering] := statement.value | none
  let references ← [statement.value, comparison, ordering].mapM qualifiedCall
  ensure (references == [("logic", "and"), ("logic", "equal"), ("logic", "less")])
  references.mapM (fun pair => resolveExport nodes 1 pair.1 pair.2)

end GeoLean.Language.V1.ProviderFunctionSource

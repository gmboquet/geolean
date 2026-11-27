import GeoLean.Language.V1.ProviderRecordSource
import GeoLean.Language.V1.FunctionBodySource
import GeoLean.Language.V1.StudySource

/-! Check the original provider's three functions and final source boundary.
Constructor spelling, argument order and annotation positions are syntax.
Typing and provider-to-owner linking remain separate judgments. -/

namespace GeoLean.Language.V1.ProviderFunctionSource

open Parser
open FunctionHeaderSource (NamedAnnotation NamedParameter)
open FunctionBodySource (PositionedFunctionBody OwnerFunctionTyping grammarFunctionReturn
  deriveOwnerFunctionReturn ownerRationalFields ownerUnsignedDigits)
open ConjunctionLetSource (deriveOwnerBindingTypes)
open RecordSource (PositionedRecord)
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

open ModulesNative (ModuleNode Packet Symbol Valid baseLinkedName graphNodesValid resolveExport)
open ImportSource (checkOriginalImports)
open EvidenceInputSource (PositionedEvidenceInput PositionedRelativityPrefix)
open ClaimSource (PositionedScientificBlock PositionedScientificProperty RelativityClaimRoleTyping
  grammarOriginalClaim
  deriveRelativityClaimRoles)
open StudySource (RelativityStudyTyping grammarOriginalStudy deriveRelativityStudyTypes)

structure PositionedLogicProvider where
  relation : PositionedProviderEnum
  comparison : PositionedProviderRecord
  conjunction : PositionedProviderRecord
  functions : List PositionedProviderFunction

inductive ProviderType where
  | rational
  | enumeration (name : String)
  | record (name : String)
  deriving BEq, DecidableEq, Repr

structure ProviderReturnTyping where
  functionName : String
  arguments : List ProviderType
  result : ProviderType
  deriving BEq, DecidableEq, Repr

private def records (provider : PositionedLogicProvider) : List PositionedProviderRecord :=
  [provider.comparison, provider.conjunction]

private def annotationType (provider : PositionedLogicProvider) (name : String) : Option ProviderType :=
  if name == "Rational" then some .rational
  else if name == provider.relation.name then some (.enumeration name)
  else (records provider).find? (fun record => record.name == name) |>.map (fun record => .record record.name)

private def typedParameter (provider : PositionedLogicProvider) (parameter : NamedParameter) :
    Option (String × ProviderType) := do
  return (parameter.name, ← annotationType provider parameter.annotation.name)

private def argumentType (relation : PositionedProviderEnum) (locals : List (String × ProviderType)) :
    Expr → Option ProviderType
  | .name _ name => locals.lookup name
  | .field _ (.name _ owner) member => do
    ensure (owner == relation.name && (locals.lookup owner).isNone)
    ensure (relation.cases.any (fun declared => declared.name == member))
    return .enumeration relation.name
  | _ => none

private def deriveProviderReturn (provider : PositionedLogicProvider) (fn : PositionedProviderFunction) :
    Option ProviderReturnTyping := do
  let locals ← fn.parameters.mapM (typedParameter provider)
  let .call _ (.name _ constructor) locations labels arguments := fn.body.statement.value | none
  ensure ((locals.lookup constructor).isNone && locations.length == arguments.length)
  ensure (labels == arguments.map (fun _ => none))
  let schema ← (records provider).find? (fun record => record.name == constructor)
  let fields ← schema.fields.mapM (typedParameter provider)
  let inferred ← arguments.mapM (argumentType provider.relation locals)
  ensure (inferred == fields.map Prod.snd)
  let result ← annotationType provider fn.result.name
  ensure (result == .record schema.name)
  return ⟨fn.name, inferred, result⟩

/-- Derive the bounded provider judgments for positional record constructor
returns, local parameter references and nullary enum selectors. The caller
provides the provider declarations that define the nominal types. -/
def deriveProviderReturns (provider : PositionedLogicProvider) : Option (List ProviderReturnTyping) :=
  provider.functions.mapM (deriveProviderReturn provider)

/-- Check the exact provider source and bind each derived judgment to its
original function, result annotation and positioned return expression. -/
def deriveOriginalProviderReturns (limits : Limits) (bytes : List UInt8)
    (provider : PositionedLogicProvider) : Option (List ProviderReturnTyping) := do
  let _ ← grammarOriginalProviderFunctions limits bytes provider.relation provider.comparison
    provider.conjunction provider.functions
  deriveProviderReturns provider

private def declaredSymbol (owner : ModuleNode) (name kind : String) (span : Span) : Symbol :=
  ⟨owner.name, owner.version, owner.sourceSha256, name, name, kind,
    span.start, span.finish, span.line, span.column⟩

private def originalProviderSymbol (provider : ModuleNode) (name kind : String) (span : Span) : Symbol :=
  let row := declaredSymbol provider name kind span
  { row with linkedName := baseLinkedName row }

private def originalProviderSymbols (provider : ModuleNode) (source : PositionedLogicProvider) : List Symbol :=
  [originalProviderSymbol provider source.relation.name "enum" source.relation.location,
   originalProviderSymbol provider source.comparison.name "record" source.comparison.location,
   originalProviderSymbol provider source.conjunction.name "record" source.conjunction.location] ++
    source.functions.map (fun fn => originalProviderSymbol provider fn.name "function" fn.body.declaration)

private def qualifiedCall : Expr → Option (String × String)
  | .call _ (.field _ (.name _ qualifier) exported) _ _ _ => some (qualifier, exported)
  | _ => none

private def checkProviderSource (limits : Limits) (providerBytes ownerBytes : List UInt8)
    (nodes : List ModuleNode) (source : PositionedLogicProvider) : Option Unit := do
  let [provider, owner] := nodes | none
  ensure (provider.sourceBytes == providerBytes.length && owner.sourceBytes == ownerBytes.length)
  ensure (graphNodesValid nodes)
  let _ ← grammarOriginalProviderFunctions limits providerBytes source.relation source.comparison
    source.conjunction source.functions
  let .ok _ := checkOriginalImports limits providerBytes nodes 0 | none
  let .ok _ := checkOriginalImports limits ownerBytes nodes 1 | none
  ensure (provider.symbols == originalProviderSymbols provider source)

/-- Bind the checked provider's complete symbol roster to the selected table,
then resolve the three original claim calls through the checked owner import.
The byte-to-digest association is supplied by the host. -/
def resolveOriginalProviderClaim (limits : Limits) (providerBytes ownerBytes : List UInt8)
    (nodes : List ModuleNode) (source : PositionedLogicProvider)
    (earlier : PositionedRelativityPrefix) (inputs : List PositionedEvidenceInput)
    (claim : PositionedScientificBlock) : Option (List String) := do
  checkProviderSource limits providerBytes ownerBytes nodes source
  let _ ← grammarOriginalClaim limits ownerBytes earlier inputs claim
  let statement ← claim.members[2]?
  let .call _ _ [_, _] [none, none] [comparison, ordering] := statement.value | none
  let references ← [statement.value, comparison, ordering].mapM qualifiedCall
  ensure (references == [("logic", "and"), ("logic", "equal"), ("logic", "less")])
  references.mapM (fun pair => resolveExport nodes 1 pair.1 pair.2)

private def originalOwnerSymbols (owner : ModuleNode) (earlier : PositionedRelativityPrefix)
    (inputs : List PositionedEvidenceInput) (claim study : PositionedScientificBlock) : List Symbol :=
  let declared := declaredSymbol owner
  [declared earlier.record.name "record" earlier.record.location,
   declared earlier.boostHeader.name "function" earlier.boostBody.declaration,
   declared earlier.intervalHeader.name "function" earlier.intervalBody.declaration,
   declared earlier.original.name "let" earlier.original.location,
   declared earlier.transformed.name "let" earlier.transformed.location,
   declared earlier.invariant.name "let" earlier.invariant.location,
   declared earlier.ordering.name "let" earlier.ordering.location] ++
    inputs.map (fun entry => declared entry.name "input" entry.location) ++
  [declared claim.name "scientific" claim.location, declared study.name "scientific" study.location]

private def sourceWord : Token → Option String
  | ⟨.word name, _⟩ => some name
  | _ => none

/-- Compare the complete source-derived symbol roster against the selected
lock. The native allocation check uses all original word tokens as the
occupied set, so a generated provider name cannot collide with source words.
The linked AST digest remains a host premise at this layer. -/
def checkOriginalW39SymbolLock (limits : Limits) (providerBytes ownerBytes : List UInt8)
    (packet : Packet) (provider : PositionedLogicProvider)
    (earlier : PositionedRelativityPrefix) (inputs : List PositionedEvidenceInput)
    (claim study : PositionedScientificBlock) : Bool :=
  let checked := do
    let [_, owner] := packet.nodes | none
    checkProviderSource limits providerBytes ownerBytes packet.nodes provider
    let _ ← grammarOriginalStudy limits ownerBytes earlier inputs claim study
    ensure (owner.symbols == originalOwnerSymbols owner earlier inputs claim study)
    let ownerTokens ← lex limits ownerBytes
    let providerTokens ← lex limits providerBytes
    let occupied := (ownerTokens ++ providerTokens).filterMap sourceWord
    ensure (packet.namingOrder == [1, 0])
    ensure (Valid { packet with initialOccupied := occupied })
  checked.isSome

structure ResolvedStatementCallTyping where
  functionSymbol : Symbol
  argumentTypes : List ProviderType
  resultSymbol : Symbol
  deriving DecidableEq

structure RelativityStatementTyping where
  ownerRecord : Symbol
  calls : List ResolvedStatementCallTyping
  deriving DecidableEq

private def resolveStatementSymbol (node : ModuleNode) (name kind : String) : Option Symbol :=
  node.symbols.find? (fun entry => entry.originalName == name && entry.kind == kind)

private def positionalPair : Expr → Option (Expr × Expr × Expr)
  | .call _ callee [_, _] [none, none] [left, right] => some (callee, left, right)
  | _ => none

private def typeStatementCall (nodes : List ModuleNode) (provider : PositionedLogicProvider)
    (providerNode : ModuleNode) (expected : String) (callee : Expr)
    (arguments : List ProviderType) : Option ResolvedStatementCallTyping := do
  let .field _ (.name _ "logic") exported := callee | none
  ensure (exported == expected)
  let linked ← resolveExport nodes 1 "logic" exported
  let symbol ← resolveStatementSymbol providerNode exported "function"
  ensure (symbol.linkedName == linked)
  let fn ← provider.functions.find? (fun entry => entry.name == exported)
  let parameters ← fn.parameters.mapM (typedParameter provider)
  ensure (parameters.map Prod.snd == arguments)
  let result ← deriveProviderReturn provider fn
  let .record name := result.result | none
  let resultSymbol ← resolveStatementSymbol providerNode name "record"
  return ⟨symbol, arguments, resultSymbol⟩

private def typeIntervalArgument (locals : List (String × String))
    (interval : OwnerFunctionTyping) (expectedReference recordName : String) :
    Expr → Option ProviderType
  | .call _ (.name _ callee) [_] [none] [.name _ reference] => do
    let argumentType ← locals.lookup reference
    ensure (callee == "interval_value" && callee == interval.functionName && reference == expectedReference)
    ensure (argumentType == recordName && argumentType == interval.parameterType && interval.returnType == "Rational")
    return .rational
  | _ => none

/-- Derive the bounded statement against resolved original provider exports.
The owner interval calls and field selection come from the lexical scope.
The two comparison result types carry the provider's original declaration
identity before entering the conjunction. -/
def deriveRelativityStatementTypes (limits : Limits) (nodes : List ModuleNode)
    (provider : PositionedLogicProvider) (record : PositionedRecord) (interval : OwnerFunctionTyping)
    (locals : List (String × String)) (statement : Expr) : Option RelativityStatementTyping := do
  let [providerNode, ownerNode] := nodes | none
  let ownerRecord ← resolveStatementSymbol ownerNode record.name "record"
  let fields ← ownerRationalFields record
  let (andCallee, equality, ordering) ← positionalPair statement
  let (equalCallee, before, after) ← positionalPair equality
  let beforeType ← typeIntervalArgument locals interval "original" record.name before
  let afterType ← typeIntervalArgument locals interval "transformed" record.name after
  let equal ← typeStatementCall nodes provider providerNode "equal" equalCallee [beforeType, afterType]
  let (lessCallee, measured, zero) ← positionalPair ordering
  let .field _ (.name _ "transformed") "time" := measured | none
  ensure (locals.lookup "transformed" == some record.name && fields.contains "time")
  let .number _ "0" := zero | none
  let digits ← ownerUnsignedDigits limits "0"
  let .integer ← CompilerNative.infer (.number digits) | none
  let .rational ← CompilerNative.numericJoin .integer .rational | none
  let less ← typeStatementCall nodes provider providerNode "less" lessCallee [.rational, .rational]
  let conjunction ← typeStatementCall nodes provider providerNode "and" andCallee
    [.record equal.resultSymbol.originalName, .record less.resultSymbol.originalName]
  return ⟨ownerRecord, [conjunction, equal, less]⟩

private structure CheckedRelativityClaimTyping where
  ownerFunctions : List OwnerFunctionTyping
  ownerBindings : List (String × String)
  roles : RelativityClaimRoleTyping
  statement : RelativityStatementTyping

private def checkedRelativityClaimTypes (limits : Limits) (providerBytes ownerBytes : List UInt8)
    (packet : Packet) (provider : PositionedLogicProvider)
    (earlier : PositionedRelativityPrefix) (inputs : List PositionedEvidenceInput)
    (claim study : PositionedScientificBlock) : Option CheckedRelativityClaimTyping := do
  ensure (checkOriginalW39SymbolLock limits providerBytes ownerBytes packet provider earlier inputs claim study)
  let boost ← deriveOwnerFunctionReturn limits earlier.record earlier.boostHeader earlier.boostBody
  let interval ← deriveOwnerFunctionReturn limits earlier.record earlier.intervalHeader earlier.intervalBody
  let locals ← deriveOwnerBindingTypes limits earlier.record [boost, interval]
    earlier.original earlier.transformed earlier.invariant earlier.ordering
  let roles ← deriveRelativityClaimRoles locals inputs claim
  let statement ← claim.members[2]?
  let types ← deriveRelativityStatementTypes limits packet.nodes provider earlier.record interval locals statement.value
  return ⟨[boost, interval], locals, roles, types⟩

/-- Check both original sources and the entire selected symbol lock. Derive
the imported statement from the same owner and provider projections. -/
def deriveOriginalRelativityStatementTypes (limits : Limits) (providerBytes ownerBytes : List UInt8)
    (packet : Packet) (provider : PositionedLogicProvider)
    (earlier : PositionedRelativityPrefix) (inputs : List PositionedEvidenceInput)
    (claim study : PositionedScientificBlock) : Option RelativityStatementTyping :=
  (checkedRelativityClaimTypes limits providerBytes ownerBytes packet provider earlier inputs claim study).map CheckedRelativityClaimTyping.statement

/-- Check the study in the original evidence and imported claim environment,
with the intended-use type obtained from the selected protocol schema bytes. -/
def deriveOriginalRelativityStudyTypes (limits : Limits) (providerBytes ownerBytes : List UInt8)
    (packet : Packet) (provider : PositionedLogicProvider)
    (earlier : PositionedRelativityPrefix) (inputs : List PositionedEvidenceInput)
    (claim study : PositionedScientificBlock) (protocolSchema : List UInt8) : Option RelativityStudyTyping := do
  let typed ← checkedRelativityClaimTypes limits providerBytes ownerBytes packet provider earlier inputs claim study
  deriveRelativityStudyTypes typed.roles claim.name study protocolSchema

private def linkedClaimCallee (nodes : List ModuleNode) (name : String) : Expr → Option Expr
  | .field location (.name _ "logic") exported => do
      ensure (exported == name)
      let target ← resolveExport nodes 1 "logic" name
      pure (.name location target)
  | _ => none

private def linkedClaimComparison (nodes : List ModuleNode) (name : String) : Expr → Option Expr
  | .call location callee [leftSpan, rightSpan] [none, none] [left, right] => do
      let target ← linkedClaimCallee nodes name callee
      pure (.call location target [leftSpan, rightSpan] [none, none] [left, right])
  | _ => none

private def linkedClaimStatement (nodes : List ModuleNode) : Expr → Option Expr
  | .call location callee [leftSpan, rightSpan] [none, none] [left, right] => do
      let target ← linkedClaimCallee nodes "and" callee
      let equal ← linkedClaimComparison nodes "equal" left
      let less ← linkedClaimComparison nodes "less" right
      pure (.call location target [leftSpan, rightSpan] [none, none] [equal, less])
  | _ => none

private def sameScientificProperty (pair : PositionedScientificProperty × PositionedScientificProperty) : Bool :=
  let (expected, supplied) := pair
  expected.name == supplied.name && expected.location == supplied.location &&
    decide (expected.value = supplied.value)

private def compareLinkedClaim (nodes : List ModuleNode)
    (claim linkedClaim : PositionedScientificBlock) : Bool :=
  let checked := do
    let [kind, subject, statement, assumptions, evidence] := claim.members | none
    let linked ← linkedClaimStatement nodes statement.value
    ensure (linkedClaim.name == claim.name && linkedClaim.location == claim.location)
    let expected := [kind, subject, { statement with value := linked }, assumptions, evidence]
    ensure (expected.length == linkedClaim.members.length)
    ensure ((expected.zip linkedClaim.members).all sameScientificProperty)
  checked.isSome

/-- The projected claim preserves its declaration and property positions,
every argument and all nested expression structure except the three selected
qualified callee rewrites. The host admits the linked bytes under the lock
digest before supplying the positioned projection. -/
def checkOriginalW39LinkedClaim (limits : Limits) (providerBytes ownerBytes : List UInt8)
    (packet : Packet) (provider : PositionedLogicProvider)
    (earlier : PositionedRelativityPrefix) (inputs : List PositionedEvidenceInput)
    (claim study linkedClaim : PositionedScientificBlock) : Bool :=
  checkOriginalW39SymbolLock limits providerBytes ownerBytes packet provider earlier inputs claim study &&
    compareLinkedClaim packet.nodes claim linkedClaim

private def providerLinkedName (symbols : List Symbol) (name : String) : Option String :=
  (symbols.find? (fun row => row.originalName == name)).map Symbol.linkedName

private def rewriteProviderAnnotation (symbols : List Symbol)
    (annotation : NamedAnnotation) : Option NamedAnnotation := do
  if annotation.name == "Rational" then pure annotation
  else
    let linked ← providerLinkedName symbols annotation.name
    pure { annotation with name := linked }

private def rewriteProviderParameter (symbols : List Symbol)
    (parameter : NamedParameter) : Option NamedParameter := do
  let annotation ← rewriteProviderAnnotation symbols parameter.annotation
  pure { parameter with annotation := annotation }

private def rewriteProviderRecord (symbols : List Symbol)
    (record : PositionedProviderRecord) : Option PositionedProviderRecord := do
  let name ← providerLinkedName symbols record.name
  let fields ← record.fields.mapM (rewriteProviderParameter symbols)
  pure { record with name := name, fields := fields }

private def rewriteConstructorArgument (symbols : List Symbol) : Expr → Option Expr
  | .field span (.name _ "Relation") selector => do
      let linked ← providerLinkedName symbols "Relation"
      -- The qualified-path rewrite uses the whole original span for both nodes.
      pure (.field span (.name span linked) selector)
  | .name span name => some (.name span name)
  | _ => none

private def rewriteProviderReturn (symbols : List Symbol) : Expr → Option Expr
  | .call span (.name calleeSpan constructor) argumentSpans argumentNames arguments => do
      let callee ← providerLinkedName symbols constructor
      let values ← arguments.mapM (rewriteConstructorArgument symbols)
      pure (.call span (.name calleeSpan callee) argumentSpans argumentNames values)
  | _ => none

private def rewriteProviderFunction (symbols : List Symbol)
    (function : PositionedProviderFunction) : Option PositionedProviderFunction := do
  let name ← providerLinkedName symbols function.name
  let parameters ← function.parameters.mapM (rewriteProviderParameter symbols)
  let result ← rewriteProviderAnnotation symbols function.result
  let value ← rewriteProviderReturn symbols function.body.statement.value
  let body := { function.body with statement := { function.body.statement with value := value } }
  pure { function with name := name, parameters := parameters, result := result, body := body }

private def sameProviderEnum (expected actual : PositionedProviderEnum) : Bool :=
  expected.name == actual.name && expected.location == actual.location &&
    (expected.cases.map (fun branch => (branch.name, branch.location))) ==
      (actual.cases.map (fun branch => (branch.name, branch.location)))

private def sameProviderRecord (expected actual : PositionedProviderRecord) : Bool :=
  expected.name == actual.name && expected.location == actual.location && expected.fields == actual.fields

private def sameProviderFunction (pair : PositionedProviderFunction × PositionedProviderFunction) : Bool :=
  let (expected, actual) := pair
  expected.name == actual.name && expected.location == actual.location &&
    expected.parameters == actual.parameters && expected.result == actual.result &&
    expected.body.declaration == actual.body.declaration && expected.body.statement == actual.body.statement

private def compareLinkedProvider (nodes : List ModuleNode)
    (source linked : PositionedLogicProvider) : Bool :=
  let checked := do
    let provider ← nodes[0]?
    let symbols := provider.symbols
    let enumName ← providerLinkedName symbols source.relation.name
    ensure (sameProviderEnum { source.relation with name := enumName } linked.relation)
    let comparison ← rewriteProviderRecord symbols source.comparison
    let conjunction ← rewriteProviderRecord symbols source.conjunction
    ensure (sameProviderRecord comparison linked.comparison && sameProviderRecord conjunction linked.conjunction)
    let functions ← source.functions.mapM (rewriteProviderFunction symbols)
    ensure (functions.length == linked.functions.length)
    ensure ((functions.zip linked.functions).all sameProviderFunction)
  checked.isSome

/-- Check the positioned provider projection against its original bytes, then
compare its selected linked projection with the six original declaration
rewrites. The host pins both projection documents and the module lock. -/
def checkOriginalW39LinkedProvider (limits : Limits) (providerBytes ownerBytes : List UInt8)
    (nodes : List ModuleNode) (source linked : PositionedLogicProvider) : Bool :=
  (checkProviderSource limits providerBytes ownerBytes nodes source).isSome &&
    compareLinkedProvider nodes source linked

/-- Compose the six provider rewrites, the original claim rewrite and the
exact canonical slices of the other twelve owner declarations. The host
extracts those slices in original order from the selected v2 documents. -/
def checkOriginalW39LinkedTree (limits : Limits) (providerBytes ownerBytes : List UInt8)
    (packet : Packet) (provider linkedProvider : PositionedLogicProvider)
    (earlier : PositionedRelativityPrefix) (inputs : List PositionedEvidenceInput)
    (claim study linkedClaim : PositionedScientificBlock)
    (originalOwner linkedOwner : List String) : Bool :=
  originalOwner.length == 12 && originalOwner == linkedOwner &&
    checkOriginalW39SymbolLock limits providerBytes ownerBytes packet provider earlier inputs claim study &&
    compareLinkedProvider packet.nodes provider linkedProvider &&
    compareLinkedClaim packet.nodes claim linkedClaim

structure LinkedRelativityTyping where
  providerNominals : List Symbol
  providerReturns : List ProviderReturnTyping
  statement : RelativityStatementTyping
  ownerFunctions : List OwnerFunctionTyping
  ownerBindings : List (String × String)
  claimRoles : RelativityClaimRoleTyping
  study : RelativityStudyTyping
  deriving DecidableEq

private def transportProviderType (provider : ModuleNode) : ProviderType → Option ProviderType
  | .rational => some .rational
  | .enumeration name => do
    let symbol ← resolveStatementSymbol provider name "enum"
    return .enumeration symbol.linkedName
  | .record name => do
    let symbol ← resolveStatementSymbol provider name "record"
    return .record symbol.linkedName

private def transportProviderReturn (provider : ModuleNode) (typing : ProviderReturnTyping) :
    Option ProviderReturnTyping := do
  let function ← resolveStatementSymbol provider typing.functionName "function"
  let arguments ← typing.arguments.mapM (transportProviderType provider)
  let result ← transportProviderType provider typing.result
  return ⟨function.linkedName, arguments, result⟩

private def typeLinkedStatementCall (node : ModuleNode) (provider : PositionedLogicProvider)
    (returns : List ProviderReturnTyping) (source : ResolvedStatementCallTyping)
    (callee : Expr) (arguments : List ProviderType) : Option ResolvedStatementCallTyping := do
  let .name _ linked := callee | none
  let original ← resolveStatementSymbol node source.functionSymbol.originalName "function"
  ensure (original == source.functionSymbol && linked == original.linkedName)
  let fn ← provider.functions.find? (fun entry => entry.name == linked)
  let parameters ← fn.parameters.mapM (typedParameter provider)
  let transported ← source.argumentTypes.mapM (transportProviderType node)
  ensure (arguments == parameters.map Prod.snd && arguments == transported)
  let typed ← returns.find? (fun entry => entry.functionName == linked)
  let result ← resolveStatementSymbol node source.resultSymbol.originalName "record"
  ensure (result == source.resultSymbol && typed.result == .record result.linkedName)
  return ⟨original, arguments, result⟩

private def typeLinkedStatement (node : ModuleNode) (provider : PositionedLogicProvider)
    (returns : List ProviderReturnTyping) (source : RelativityStatementTyping)
    (linkedClaim : PositionedScientificBlock) : Option RelativityStatementTyping := do
  let [sourceAnd, sourceEqual, sourceLess] := source.calls | none
  let statement ← linkedClaim.members[2]?
  let (andCallee, equality, ordering) ← positionalPair statement.value
  let (equalCallee, _, _) ← positionalPair equality
  let (lessCallee, _, _) ← positionalPair ordering
  let equal ← typeLinkedStatementCall node provider returns sourceEqual equalCallee [.rational, .rational]
  let less ← typeLinkedStatementCall node provider returns sourceLess lessCallee [.rational, .rational]
  let conjunction ← typeLinkedStatementCall node provider returns sourceAnd andCallee
    [.record equal.resultSymbol.linkedName, .record less.resultSymbol.linkedName]
  return ⟨source.ownerRecord, [conjunction, equal, less]⟩

/-- Check type preservation of the complete bounded v2 link. Provider
constructor and call judgments are rederived under the selected linked names
and compared against the original issuers. The exact retained owner slices
carry their original typing and study judgments into the linked module. -/
def deriveOriginalW39LinkedTypes (limits : Limits) (providerBytes ownerBytes : List UInt8)
    (packet : Packet) (provider linkedProvider : PositionedLogicProvider)
    (earlier : PositionedRelativityPrefix) (inputs : List PositionedEvidenceInput)
    (claim study linkedClaim : PositionedScientificBlock) (protocolSchema : List UInt8)
    (originalOwner linkedOwner : List String) : Option LinkedRelativityTyping := do
  ensure (originalOwner.length == 12 && originalOwner == linkedOwner)
  ensure (compareLinkedProvider packet.nodes provider linkedProvider && compareLinkedClaim packet.nodes claim linkedClaim)
  let source ← checkedRelativityClaimTypes limits providerBytes ownerBytes packet provider earlier inputs claim study
  let node ← packet.nodes[0]?
  let relation ← resolveStatementSymbol node provider.relation.name "enum"
  let comparison ← resolveStatementSymbol node provider.comparison.name "record"
  let conjunction ← resolveStatementSymbol node provider.conjunction.name "record"
  let originalReturns ← deriveProviderReturns provider
  let expected ← originalReturns.mapM (transportProviderReturn node)
  let returns ← deriveProviderReturns linkedProvider
  ensure (returns == expected)
  let statement ← typeLinkedStatement node linkedProvider returns source.statement linkedClaim
  let studyTypes ← deriveRelativityStudyTypes source.roles claim.name study protocolSchema
  return ⟨[relation, comparison, conjunction], returns, statement, source.ownerFunctions, source.ownerBindings,
    source.roles, studyTypes⟩

end GeoLean.Language.V1.ProviderFunctionSource

import GeoLean.Language.V1.EvidenceInputSource

/-! Check the original claim's header and ordered property expressions.
The check preserves source positions and call syntax. It does not resolve
provider symbols, admit evidence or establish the claim's truth. -/

namespace GeoLean.Language.V1.ClaimSource

open Parser
open FunctionBodySource (grammarPositionedExpression deriveOwnerFunctionReturn)
open ConjunctionLetSource (deriveOwnerBindingTypes)
open EvidenceInputSource (PositionedEvidenceInput PositionedRelativityPrefix grammarOriginalEvidenceInputs)

structure PositionedScientificProperty where
  location : Span
  name : String
  value : Expr

structure PositionedScientificBlock where
  location : Span
  name : String
  members : List PositionedScientificProperty

private def grammarScientificProperty (limits : Limits) (bytes : List UInt8)
    (start : Cursor) (property : PositionedScientificProperty) : Option Cursor := do
  let (opening, afterName) ← consume bytes start (.word property.name)
  let (_, afterEquals) ← consume bytes afterName (.symbol "=")
  let (_, afterValue) ← grammarPositionedExpression limits bytes 0 property.value afterEquals
  let (semicolon, next) ← consume bytes afterValue (.symbol ";")
  ensure (property.location == ⟨opening.location.start, semicolon.location.finish,
    opening.location.line, opening.location.column⟩)
  pure next

/-- Check the original category, name, ordered properties and delimiters of
a scientific block. Property names can be contextual keywords. -/
def grammarScientificBlock (limits : Limits) (bytes : List UInt8) (category : String)
    (block : PositionedScientificBlock) (start : Cursor) : Option Cursor := do
  ensure (!keyword block.name)
  let (opening, afterCategory) ← consume bytes start (.word category)
  let (_, afterName) ← consume bytes afterCategory (.word block.name)
  let (_, afterOpen) ← consume bytes afterName (.symbol "{")
  let afterMembers ← block.members.foldlM (grammarScientificProperty limits bytes) afterOpen
  let (closing, next) ← consume bytes afterMembers (.symbol "}")
  ensure (block.location == ⟨opening.location.start, closing.location.finish,
    opening.location.line, opening.location.column⟩)
  pure next

/-- Check the claim immediately after the four evidence inputs. -/
def grammarOriginalClaim (limits : Limits) (bytes : List UInt8)
    (earlier : PositionedRelativityPrefix) (inputs : List PositionedEvidenceInput)
    (claim : PositionedScientificBlock) : Option Cursor := do
  let start ← grammarOriginalEvidenceInputs limits bytes earlier inputs
  ensure (claim.members.map (·.name) == ["kind", "subject", "statement", "assumptions", "evidence"])
  grammarScientificBlock limits bytes "claim" claim start

def checkOriginalClaim (limits : Limits) (bytes : List UInt8)
    (earlier : PositionedRelativityPrefix) (inputs : List PositionedEvidenceInput)
    (claim : PositionedScientificBlock) : Bool :=
  (grammarOriginalClaim limits bytes earlier inputs claim).isSome

structure ResolvedClaimRole where
  propertyName : String
  referenceName : String
  nominalType : String
  deriving DecidableEq

structure RelativityClaimRoleTyping where
  inputs : List (String × String)
  roles : List ResolvedClaimRole
  deriving DecidableEq

private def evidenceInputTypes : List (String × String) :=
  [("checked_evidence", "Certificate"), ("assumptions", "AssumptionSet"),
   ("assurance_plan", "AssurancePlan"), ("protocol", "ValidationProtocol")]

private def resolveClaimRole (scope : List (String × String))
    (property : PositionedScientificProperty)
    (expectedProperty expectedReference expectedType : String) : Option ResolvedClaimRole := do
  let .name _ reference := property.value | none
  ensure (property.name == expectedProperty && reference == expectedReference)
  let nominalType ← scope.lookup reference
  ensure (nominalType == expectedType)
  return ⟨property.name, reference, nominalType⟩

/-- Extend the checked owner scope with the four original evidence types and
resolve three claim properties. The statement is a separate type judgment,
and nominal declarations alone carry no evidence or qualification authority. -/
def deriveRelativityClaimRoles (locals : List (String × String))
    (inputs : List PositionedEvidenceInput) (claim : PositionedScientificBlock) :
    Option RelativityClaimRoleTyping := do
  let inputTypes := inputs.map (fun input => (input.name, input.annotation.name))
  ensure (inputTypes == evidenceInputTypes && inputTypes.all (fun entry => (locals.lookup entry.1).isNone))
  let scope := locals ++ inputTypes
  let [kind, subject, statement, assumptions, evidence] := claim.members | none
  ensure (claim.name == "invariance" && kind.name == "kind" && statement.name == "statement")
  let .string _ "mathematical" := kind.value | none
  let subject ← resolveClaimRole scope subject "subject" "transformed" "Separation"
  let assumptions ← resolveClaimRole scope assumptions "assumptions" "assumptions" "AssumptionSet"
  let evidence ← resolveClaimRole scope evidence "evidence" "checked_evidence" "Certificate"
  return ⟨inputTypes, [subject, assumptions, evidence]⟩

/-- Check the original prefix through the claim, then derive the lexical
and nominal contexts from those same source-bound declarations. -/
def deriveOriginalRelativityClaimRoles (limits : Limits) (bytes : List UInt8)
    (earlier : PositionedRelativityPrefix) (inputs : List PositionedEvidenceInput)
    (claim : PositionedScientificBlock) : Option RelativityClaimRoleTyping := do
  let _ ← grammarOriginalClaim limits bytes earlier inputs claim
  let boost ← deriveOwnerFunctionReturn limits earlier.record earlier.boostHeader earlier.boostBody
  let interval ← deriveOwnerFunctionReturn limits earlier.record earlier.intervalHeader earlier.intervalBody
  let locals ← deriveOwnerBindingTypes limits earlier.record [boost, interval]
    earlier.original earlier.transformed earlier.invariant earlier.ordering
  deriveRelativityClaimRoles locals inputs claim

end GeoLean.Language.V1.ClaimSource

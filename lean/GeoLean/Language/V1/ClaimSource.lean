import GeoLean.Language.V1.EvidenceInputSource

/-! Check the original claim's header and ordered property expressions.
The check preserves source positions and call syntax. It does not resolve
provider symbols, admit evidence or establish the claim's truth. -/

namespace GeoLean.Language.V1.ClaimSource

open Parser
open FunctionBodySource (grammarPositionedExpression)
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

end GeoLean.Language.V1.ClaimSource

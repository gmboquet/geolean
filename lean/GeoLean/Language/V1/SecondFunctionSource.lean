import GeoLean.Language.V1.FunctionBodySource

/-! Match the function immediately after the checked return-record function.
Its parameter names the preceding local record and its result uses an
original primitive annotation. The return positions and syntax are checked
without assigning types to the expression. -/

namespace GeoLean.Language.V1.SecondFunctionSource

open Parser
open RecordSource (PositionedRecord)
open FunctionHeaderSource (PositionedFunctionHeader grammarFunctionPrefix)
open FunctionBodySource (PositionedFunctionBody OwnerFunctionTyping deriveOwnerFunctionReturn
  grammarFollowingFunctionBody grammarFunctionReturn)

def grammarOriginalSecondFunction (limits : Limits) (bytes : List UInt8)
    (record : PositionedRecord) (firstHeader : PositionedFunctionHeader)
    (firstBody : PositionedFunctionBody) (secondHeader : PositionedFunctionHeader)
    (secondBody : PositionedFunctionBody) : Option Cursor := do
  let start ← grammarFollowingFunctionBody limits bytes record firstHeader firstBody
  let (opening, afterArrow) ←
    grammarFunctionPrefix bytes record secondHeader.name secondHeader.parameter start
  let result := secondHeader.result
  let afterType ← grammarType bytes (.primitive result.location result.name) afterArrow
  let (_, afterBodyOpen) ← consume bytes afterType (.symbol "{")
  ensure (secondHeader.location == ⟨opening.location.start, result.location.finish,
    opening.location.line, opening.location.column⟩)
  grammarFunctionReturn limits bytes secondHeader.location secondBody
    (fun expression => match expression with | .binary .. => true | _ => false) afterBodyOpen

def checkOriginalSecondFunction (limits : Limits) (bytes : List UInt8)
    (record : PositionedRecord) (firstHeader : PositionedFunctionHeader)
    (firstBody : PositionedFunctionBody) (secondHeader : PositionedFunctionHeader)
    (secondBody : PositionedFunctionBody) : Bool :=
  (grammarOriginalSecondFunction limits bytes record firstHeader firstBody secondHeader secondBody).isSome

/-- Bind the exact source schema and both positioned owner returns to their
derived parameter and result types. -/
def deriveOriginalOwnerFunctionReturns (limits : Limits) (bytes : List UInt8)
    (record : PositionedRecord) (firstHeader : PositionedFunctionHeader)
    (firstBody : PositionedFunctionBody) (secondHeader : PositionedFunctionHeader)
    (secondBody : PositionedFunctionBody) : Option (List OwnerFunctionTyping) := do
  let _ ← grammarOriginalSecondFunction limits bytes record firstHeader firstBody secondHeader secondBody
  let first ← deriveOwnerFunctionReturn limits record firstHeader firstBody
  let second ← deriveOwnerFunctionReturn limits record secondHeader secondBody
  return [first, second]

end GeoLean.Language.V1.SecondFunctionSource

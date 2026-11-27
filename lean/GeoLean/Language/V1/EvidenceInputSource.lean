import GeoLean.Language.V1.ConjunctionLetSource

/-! Match the original block of four named evidence inputs. The annotations
are source-level names. This check does not admit evidence values or assign
the scientific meaning of an annotation. -/

namespace GeoLean.Language.V1.EvidenceInputSource

open Parser
open RecordSource (PositionedRecord)
open FunctionHeaderSource (NamedAnnotation PositionedFunctionHeader)
open FunctionBodySource (PositionedFunctionBody)
open TypedLetSource (PositionedTypedLet)
open CallLetSource (PositionedUntypedLet)
open ConjunctionLetSource (grammarOriginalConjunctionLet)

structure PositionedRelativityPrefix where
  record : PositionedRecord
  boostHeader : PositionedFunctionHeader
  boostBody : PositionedFunctionBody
  intervalHeader : PositionedFunctionHeader
  intervalBody : PositionedFunctionBody
  original : PositionedTypedLet
  transformed : PositionedUntypedLet
  invariant : PositionedUntypedLet
  ordering : PositionedUntypedLet

structure PositionedEvidenceInput where
  location : Span
  name : String
  annotation : NamedAnnotation

private def grammarEvidenceInput (bytes : List UInt8) (start : Cursor)
    (input : PositionedEvidenceInput) : Option Cursor := do
  ensure (!keyword input.name && !keyword input.annotation.name)
  let (opening, afterInput) ← consume bytes start (.word "input")
  let (_, afterName) ← consume bytes afterInput (.word input.name)
  let (_, afterColon) ← consume bytes afterName (.symbol ":")
  let (annotation, afterType) ← consume bytes afterColon (.word input.annotation.name)
  ensure (annotation.location == input.annotation.location)
  let (semicolon, finish) ← consume bytes afterType (.symbol ";")
  ensure (input.location == ⟨opening.location.start, semicolon.location.finish,
    opening.location.line, opening.location.column⟩)
  pure finish

/-- Check the four input declarations in original order and return the cursor
before the following claim. Confirm the claim token without consuming it. -/
def grammarOriginalEvidenceInputs (limits : Limits) (bytes : List UInt8)
    (earlier : PositionedRelativityPrefix) (inputs : List PositionedEvidenceInput) : Option Cursor := do
  let start ← grammarOriginalConjunctionLet limits bytes earlier.record earlier.boostHeader earlier.boostBody
    earlier.intervalHeader earlier.intervalBody earlier.original earlier.transformed earlier.invariant earlier.ordering
  ensure (inputs.length == 4)
  let finish ← inputs.foldlM (grammarEvidenceInput bytes) start
  let _ ← consume bytes finish (.word "claim")
  pure finish

def checkOriginalEvidenceInputs (limits : Limits) (bytes : List UInt8)
    (earlier : PositionedRelativityPrefix) (inputs : List PositionedEvidenceInput) : Bool :=
  (grammarOriginalEvidenceInputs limits bytes earlier inputs).isSome

end GeoLean.Language.V1.EvidenceInputSource

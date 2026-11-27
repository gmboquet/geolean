import GeoLean.Language.V1.ClaimSource

/-! Check the original study, its ordered property expressions, and the end
of the module. The reference to the claim is checked as source spelling.
Study execution, name resolution and typing remain outside this check. -/

namespace GeoLean.Language.V1.StudySource

open Parser
open EvidenceInputSource (PositionedEvidenceInput PositionedRelativityPrefix)
open ClaimSource (PositionedScientificBlock grammarOriginalClaim grammarScientificBlock)

/-- Match the study immediately after the original claim. Consume the final
trivia and EOF and require the original token stream to be exhausted. -/
def grammarOriginalStudy (limits : Limits) (bytes : List UInt8)
    (earlier : PositionedRelativityPrefix) (inputs : List PositionedEvidenceInput)
    (claim study : PositionedScientificBlock) : Option Cursor := do
  let start ← grammarOriginalClaim limits bytes earlier inputs claim
  ensure (study.members.map (·.name) == ["assurance", "execute", "claims", "use", "report"])
  let [_, execution, claims, _, _] := study.members | none
  let .array _ [] := execution.value | none
  let .array _ [.name _ reference] := claims.value | none
  ensure (reference == claim.name)
  let endOfStudy ← grammarScientificBlock limits bytes "study" study start
  let (eof, finish) ← consume bytes endOfStudy .eof
  ensure (eof.location.start == bytes.length && finish.tokens.isEmpty)
  pure finish

def checkOriginalStudy (limits : Limits) (bytes : List UInt8)
    (earlier : PositionedRelativityPrefix) (inputs : List PositionedEvidenceInput)
    (claim study : PositionedScientificBlock) : Bool :=
  (grammarOriginalStudy limits bytes earlier inputs claim study).isSome

end GeoLean.Language.V1.StudySource

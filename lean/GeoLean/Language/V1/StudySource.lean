import GeoLean.Language.V1.ClaimSource

/-! Check the original study, its ordered property expressions, and the end
of the module. The reference to the claim is checked as source spelling.
Study execution, name resolution and typing remain outside this check. -/

namespace GeoLean.Language.V1.StudySource

open Parser
open EvidenceInputSource (PositionedEvidenceInput PositionedRelativityPrefix)
open ClaimSource (PositionedScientificBlock RelativityClaimRoleTyping
  grammarOriginalClaim grammarScientificBlock)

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

structure RelativityStudyTyping where
  assuranceReference : String
  assuranceType : String
  executionCount : Nat
  claimReferences : List String
  protocolReference : String
  intendedUseField : String
  intendedUseType : String
  report : String
  deriving DecidableEq

/-- Read the exact selected first protocol field from the bounded original
class excerpt. The host measures the whole schema source and selects this
prefix of its direct class body. No Python program is evaluated. -/
private def protocolIntendedUseType (original : List UInt8) : Option String := do
  let header := original.takeWhile (· != 10)
  let _ :: body := original.dropWhile (· != 10) | none
  let field := body.dropWhile (· != 10)
  ensure (header == utf8Bytes "class ValidationProtocol:" && field == utf8Bytes "\n\n    intended_use: str\n")
  return "String"

/-- Type the original study properties from the checked evidence scope, the
checked claim name and the provider schema. An empty execution list has no
execution effect. These judgments carry no empirical authority. -/
def deriveRelativityStudyTypes (claimRoles : RelativityClaimRoleTyping)
    (checkedClaim : String) (study : PositionedScientificBlock)
    (protocolSchema : List UInt8) : Option RelativityStudyTyping := do
  ensure (study.name == "relativity_check" && checkedClaim == "invariance")
  ensure (study.members.map (·.name) == ["assurance", "execute", "claims", "use", "report"])
  let [assurance, execution, claims, use, report] := study.members | none
  let .name _ "assurance_plan" := assurance.value | none
  let assuranceType ← claimRoles.inputs.lookup "assurance_plan"
  ensure (assuranceType == "AssurancePlan")
  let .array _ [] := execution.value | none
  let .array _ [.name _ selectedClaim] := claims.value | none
  ensure (selectedClaim == checkedClaim)
  let .field _ (.name _ "protocol") "intended_use" := use.value | none
  ensure (claimRoles.inputs.lookup "protocol" == some "ValidationProtocol")
  let useType ← protocolIntendedUseType protocolSchema
  let .string _ "relativity-invariant" := report.value | none
  return ⟨"assurance_plan", assuranceType, 0, [selectedClaim], "protocol", "intended_use", useType,
    "relativity-invariant"⟩

end GeoLean.Language.V1.StudySource

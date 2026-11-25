import GeoLean.Coupling.WaterCarbonPrefix
import GeoLean.Wire.Fields

/-! Confirm the signed support statement against the host's measured original
indices. The statement certifies correspondence before the additional geometry
and rate premises needed for signed prefix conservation. -/
namespace GeoLean.Coupling.WaterCarbonSupportStatement

open GeoLean.Coupling.WaterCarbonPrefix (Support)
open GeoLean.General (SourceIndex)
open GeoLean.Wire GeoLean.Wire.Fields

structure Context where
  publication : String
  proofRequest : String
  linkGraph : String
  publishedApproval : String
  candidate : String × String × String

private def candidateMatches (candidate : String × String × String) (value : Value) :
    Option Unit := do
  let fields ← object? ["source_digest", "build_digest", "registry_digest"] value
  literal? candidate.1 (← field? fields "source_digest")
  literal? candidate.2.1 (← field? fields "build_digest")
  literal? candidate.2.2 (← field? fields "registry_digest")

def contextMatches (context : Context) (fields : List (String × Value)) : Option Unit := do
  literal? context.publication (← field? fields "publication_sha256")
  literal? context.proofRequest (← field? fields "proof_request_sha256")
  literal? context.linkGraph (← field? fields "link_graph_sha256")
  literal? context.publishedApproval (← field? fields "published_approval_sha256")
  candidateMatches context.candidate (← field? fields "candidate")

private def index? (value : Value) : Option SourceIndex := do
  let fields ← object? ["digest", "bytes"] value
  let .string digest ← field? fields "digest" | none
  let bytes ← field? fields "bytes" >>= natural? (4 * 1024 * 1024)
  guard (0 < bytes)
  return ⟨digest, bytes⟩

def decodeSupport (value : Value) : Option Support := do
  let fields ← object? ["transferRequest", "donorField", "donorMesh", "receiverMesh",
    "overlapAreas", "commonClock", "receiverDeclaration"] value
  let get name := field? fields name >>= index?
  return ⟨← get "transferRequest", ← get "donorField", ← get "donorMesh", ← get "receiverMesh",
    ← get "overlapAreas", ← get "commonClock", ← get "receiverDeclaration"⟩

def decodeStatement (context : Context) (value : Value) : Option Support := do
  let fields ← object? ["format", "role", "declaration", "publication_sha256", "proof_request_sha256",
    "link_graph_sha256", "published_approval_sha256", "candidate", "support"] value
  literal? "geolean-water-carbon-shared-support-statement/1" (← field? fields "format")
  literal? "shared_support" (← field? fields "role")
  literal? "WaterCarbonSupportInput.checkedSharedSupport" (← field? fields "declaration")
  contextMatches context fields
  field? fields "support" >>= decodeSupport

def matchesBytes (limits : Limits) (context : Context) (selected : Support) (raw : List UInt8) : Bool :=
  decide (decodeBytes (decodeStatement context) raw limits = some selected)

/-- The original signed bytes decode to the exact selected support in this
publication context. The measured digests and lengths are host premises. -/
def Corresponds (limits : Limits) (context : Context) (selected : Support) (raw : List UInt8) : Prop :=
  ∃ value, Grammar.ByteDocument raw value ∧ Grammar.Admissible limits raw value ∧
    decodeStatement context value = some selected

theorem matches_exact {limits context selected raw} :
    matchesBytes limits context selected raw = true ↔
      decodeBytes (decodeStatement context) raw limits = some selected := by
  simp [matchesBytes]

theorem matches_sound {limits context selected raw} (h : matchesBytes limits context selected raw = true) :
    Corresponds limits context selected raw :=
  decodeBytes_sound (matches_exact.mp h)

/-- Keep the original-byte proposition in the named result. A refusal carries
the exact false equality check for the same signed bytes. -/
theorem decideCorrespondence {limits context selected raw}
    (result : {accepted : Bool // matchesBytes limits context selected raw = accepted}) :
    if result.val then Corresponds limits context selected raw
    else decodeBytes (decodeStatement context) raw limits ≠ some selected := by
  obtain ⟨accepted, h⟩ := result
  cases accepted with
  | false =>
    change decodeBytes (decodeStatement context) raw limits ≠ some selected
    intro equal
    have checked := matches_exact.mpr equal
    rw [h] at checked
    contradiction
  | true =>
    exact matches_sound h

#print axioms matches_exact
#print axioms matches_sound
#print axioms decideCorrespondence

end GeoLean.Coupling.WaterCarbonSupportStatement

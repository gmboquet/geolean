import GeoLean.OneStrata.R03.PriorContradiction
import GeoLean.Wire.CanonicalRuntime

/-! The internal OneStrata R03 result digest measures the canonical JSON
body, with the top-level result digest removed. The verifier supplies SHA-256
as for the independent full report pin. -/
namespace GeoLean.OneStrata.R03.ReportDigest

open GeoLean.Wire
open GeoLean.Proof.ControlledStudyOriginals (Hasher Pinned)
open GeoLean.Proof.OneStrataRegisteredChart (pin?)
open PriorContradiction (ablationLimits)

/-- Only the top-level self-reference is removed. Values under all other
keys, including keys of the same name nested inside those values, are kept. -/
def body? (report : Value) : Option (String × Value) := do
  let .object fields := report | none
  let (claimed, payload) := fields.partition fun item => item.1 == "result_sha256"
  let [(_, pin)] := claimed | none
  return (← pin? pin, .object payload)

structure Checked (hash : Hasher) (report : Value) where
  claim : String
  body : Value
  canonicalBody : List UInt8
  bodyRead : body? report = some (claim, body)
  encoded : Canonical.canonicalEncodeFast body ablationLimits = .ok canonicalBody
  digest : Pinned hash canonicalBody claim

def check (hash : Hasher) (report : Value) : Option (Checked hash report) := do
  let ⟨(claim, body), bodyRead⟩ ← (body? report).attach
  match encoded : Canonical.canonicalEncodeFast body ablationLimits with
  | .error _ => none
  | .ok bytes =>
    if digest : Pinned hash bytes claim then
      some ⟨claim, body, bytes, bodyRead, encoded, digest⟩
    else none

/-- The admitted internal identity is over the canonical body directly. -/
theorem Checked.canonical_preimage {hash : Hasher} {report : Value} (checked : Checked hash report) :
    Canonical.canonicalEncode checked.body ablationLimits = .ok checked.canonicalBody ∧
      parseBytes checked.canonicalBody ablationLimits = .ok (Canonical.normalize checked.body) ∧
      hash checked.canonicalBody = checked.claim := by
  have encoded := checked.encoded
  rw [Canonical.canonicalEncodeFast_eq] at encoded
  exact ⟨encoded, (Canonical.canonicalEncode_sound encoded).2, checked.digest.2.2⟩

#print axioms Checked.canonical_preimage

end GeoLean.OneStrata.R03.ReportDigest

import GeoLean.Wire.CanonicalCompleteness

namespace GeoLean.Wire.Canonical

inductive DigestDomain where
  | geoLeanCoreV02
  | sciCertCoreV02
  deriving DecidableEq, Repr

def DigestDomain.preimage : DigestDomain → List UInt8 → List UInt8
  | .geoLeanCoreV02 => geoleanHashPreimage
  | .sciCertCoreV02 => hashPreimage

theorem DigestDomain.of_preimage_eq {left right : DigestDomain} {a b : List UInt8}
    (equal : left.preimage a = right.preimage b) : left = right := by
  cases left <;> cases right <;> try rfl
  · have heads : some (UInt8.ofNat 'g'.toNat) = some (UInt8.ofNat 's'.toNat) := congrArg List.head? equal
    exact False.elim ((by decide : some (UInt8.ofNat 'g'.toNat) ≠ some (UInt8.ofNat 's'.toNat)) heads)
  · have heads : some (UInt8.ofNat 's'.toNat) = some (UInt8.ofNat 'g'.toNat) := congrArg List.head? equal
    exact False.elim ((by decide : some (UInt8.ofNat 's'.toNat) ≠ some (UInt8.ofNat 'g'.toNat)) heads)

structure CheckedSource (input : List UInt8) (limits : Limits) where
  value : Value
  canonical : List UInt8
  parsed : parseBytes input limits = .ok value
  exactCanonical : canonical = candidate value

/-- Parse the original bytes once. The emitted canonical bytes satisfy the
    same grammar and limits by the canonical encoder's completeness theorem. -/
def checkSource (input : List UInt8) (limits : Limits := {}) : Except Error (CheckedSource input limits) :=
  match parsed : parseBytes input limits with
  | .error error => .error error
  | .ok value => .ok ⟨value, candidateFast value, parsed, candidateFast_eq value⟩

def CheckedSource.preimage {input limits} (checked : CheckedSource input limits) (domain : DigestDomain) : List UInt8 :=
  domain.preimage checked.canonical

theorem CheckedSource.sound {input limits} (checked : CheckedSource input limits) :
    Grammar.ByteDocument input checked.value ∧ Grammar.Admissible limits input checked.value ∧
      Grammar.ByteDocument checked.canonical (normalize checked.value) ∧
      Grammar.Admissible limits checked.canonical (normalize checked.value) ∧
      checked.canonical.length ≤ input.length := by
  obtain ⟨document, bounded⟩ := Grammar.decoder_sound _ _ _ checked.parsed
  rw [checked.exactCanonical]
  exact ⟨document, bounded, candidate_grammar document.2, candidate_admissible document bounded,
    by simpa only [List.length_map] using candidate_length document.2⟩

theorem CheckedSource.ingress_agrees {input limits} (checked : CheckedSource input limits) :
    canonicalizeBytesFast input limits = .ok checked.canonical ∧
      canonicalEncodeFast checked.value limits = .ok checked.canonical := by
  rw [checked.exactCanonical, canonicalEncodeFast_eq]
  exact ⟨canonicalizeBytesFast_complete checked.parsed, canonicalEncode_complete checked.parsed⟩

theorem checkSource_of_canonicalEncodeFast {value : Value} {limits : Limits} {bytes : List UInt8}
    (keys : WellKeyed value) (encoded : canonicalEncodeFast value limits = .ok bytes) :
    ∃ reopened : CheckedSource bytes limits, checkSource bytes limits = .ok reopened ∧
      reopened.value = normalize value ∧ reopened.canonical = bytes := by
  have encodedExact : canonicalEncode value limits = .ok bytes := by
    simpa only [canonicalEncodeFast_eq] using encoded
  obtain ⟨exactBytes, parsed⟩ := canonicalEncode_sound encodedExact
  refine ⟨⟨normalize value, candidateFast (normalize value), parsed, candidateFast_eq _⟩,
    ?_, rfl, ?_⟩
  · unfold checkSource
    split
    · rename_i error failed
      rw [parsed] at failed
      contradiction
    · rename_i observed read
      have same : observed = normalize value := Except.ok.inj (read.symm.trans parsed)
      subst observed
      rfl
  · change candidateFast (normalize value) = bytes
    rw [candidateFast_eq, exactBytes]
    simp [candidate, normalize_idempotent keys]

theorem CheckedSource.preimage_meaning_iff {a b limitsA limitsB}
    (first : CheckedSource a limitsA) (second : CheckedSource b limitsB) (domain : DigestDomain) :
    first.preimage domain = second.preimage domain ↔ Same first.value second.value := by
  have firstEncoded : canonicalEncode first.value limitsA = .ok first.canonical :=
    (canonicalEncodeFast_eq _ _).symm.trans first.ingress_agrees.2
  have secondEncoded : canonicalEncode second.value limitsB = .ok second.canonical :=
    (canonicalEncodeFast_eq _ _).symm.trans second.ingress_agrees.2
  have firstKeys := accepted_wellKeyed first.parsed
  have secondKeys := accepted_wellKeyed second.parsed
  cases domain with
  | geoLeanCoreV02 => exact geoleanHashPreimage_meaning_iff firstKeys secondKeys firstEncoded secondEncoded
  | sciCertCoreV02 => exact hashPreimage_meaning_iff firstKeys secondKeys firstEncoded secondEncoded

/-- A checked preimage retains the selected namespace and the normalized
    meaning of the original, even when the two originals use different limits. -/
theorem CheckedSource.selected_preimage_meaning_iff {a b limitsA limitsB}
    (first : CheckedSource a limitsA) (second : CheckedSource b limitsB) (left right : DigestDomain) :
    first.preimage left = second.preimage right ↔ left = right ∧ Same first.value second.value := by
  constructor
  · intro equal
    have domain := DigestDomain.of_preimage_eq equal
    subst right
    exact ⟨rfl, (first.preimage_meaning_iff second left).mp equal⟩
  · rintro ⟨rfl, meaning⟩
    exact (first.preimage_meaning_iff second left).mpr meaning

#print axioms DigestDomain.of_preimage_eq
#print axioms CheckedSource.selected_preimage_meaning_iff
#print axioms checkSource_of_canonicalEncodeFast

end GeoLean.Wire.Canonical

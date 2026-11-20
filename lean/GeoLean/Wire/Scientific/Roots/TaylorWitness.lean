import GeoLean.Wire.Scientific.Roots.RuleWitnesses
import GeoLean.Wire.Scientific.Predicates.Concentration

namespace GeoLean.Scientific.Roots

open GeoLean.Wire GeoLean.Scientific.Objects GeoLean.Scientific.Predicates

structure CheckedTaylorWitness (bytes : List UInt8) (limits : Limits) where
  argument : RationalLiteral
  degree : Nat
  lower : RationalLiteral
  source : GeoLean.Wire.Value
  parsed : parseBytes bytes limits = .ok source
  typed : decodeWitness "exp-lower/v1" (Canonical.normalizeFast source) =
    some (.exponential argument degree lower)
  bound : TaylorBound argument.value degree lower.value

def checkTaylorWitness (bytes : List UInt8) (limits : Limits) : Option (CheckedTaylorWitness bytes limits) :=
  match parsed : parseBytes bytes limits with
  | .error _ => none
  | .ok source =>
    match typed : decodeWitness "exp-lower/v1" (Canonical.normalizeFast source) with
    | some (.exponential argument degree lower) => do
      let bound ← certifyTaylorBound argument.value degree lower.value
      some ⟨argument, degree, lower, source, parsed, typed, bound⟩
    | _ => none

theorem CheckedTaylorWitness.original {bytes limits} (certificate : CheckedTaylorWitness bytes limits) :
    Grammar.ByteDocument bytes certificate.source ∧ Grammar.Admissible limits bytes certificate.source ∧
      Canonical.normalizeFast certificate.source =
        witnessValue (.exponential certificate.argument certificate.degree certificate.lower) := by
  obtain ⟨document, admissible⟩ := Grammar.decoder_sound _ _ _ certificate.parsed
  exact ⟨document, admissible, (decodeWitness_source certificate.typed).1⟩

theorem CheckedTaylorWitness.sound {bytes limits} (certificate : CheckedTaylorWitness bytes limits) :
    (certificate.lower.value : ℝ) ≤ Real.exp (certificate.argument.value : ℝ) :=
  certificate.bound.sound

end GeoLean.Scientific.Roots

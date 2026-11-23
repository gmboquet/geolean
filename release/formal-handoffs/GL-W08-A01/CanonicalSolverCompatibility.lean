import GeoLean.Wire.CanonicalSource
import GeoLean.General.SolverSource

namespace GeoLean.ExactArraysHandoff

open GeoLean.Wire GeoLean.Wire.Canonical GeoLean.Wire.Fields
open GeoLean.General.LinearSystem GeoLean.General.SolverSource

/-- Both handoffs refer to the same decoded original request and its exact CSR field. -/
theorem canonical_source_operator {input : List UInt8} {limits : Limits} {bits : Nat}
    {claim : Claim} (source : CheckedSource input limits)
    (accepted : decodeBytes (decodeClaim bits) input limits = some claim) :
    Grammar.ByteDocument input source.value ∧ Grammar.Admissible limits input source.value ∧
      ∃ fields operator,
        object? ["format", "operator", "rhs", "candidate", "qoi", "coordinate_radius"] source.value =
          some fields ∧
        field? fields "operator" = some operator ∧
        decodeCSR bits operator = some claim.approximation.operator := by
  have decoded : decodeClaim bits source.value = some claim := by
    simpa [decodeBytes, source.parsed] using accepted
  exact ⟨source.sound.1, source.sound.2.1, decodeClaim_operator_source decoded⟩

#print axioms canonical_source_operator

end GeoLean.ExactArraysHandoff

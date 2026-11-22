import GeoLean.General.SolverSource
import GeoLean.Wire.IEEE

/-! Additive original-byte finite-IEEE residual-enclosure path.  The established
legacy solver decoder and certificate are imported unchanged. -/
namespace GeoLean.General.SolverSource
open GeoLean.Wire GeoLean.Wire.Fields GeoLean.General.LinearSystem
open scoped BigOperators

structure SourcePacket where
  linear : Packet
  residualEnclosure : IEEEResidual.Enclosure
  deriving DecidableEq

def ValidArithmetic (packet : SourcePacket) : Prop :=
  0 ≤ packet.linear.residualUpper ∧
    (IEEE.checkEnclosure packet.linear.residualUpper packet.residualEnclosure).isSome = true

instance (packet : SourcePacket) : Decidable (ValidArithmetic packet) := by
  unfold ValidArithmetic; infer_instance

/-- Recover the finite endpoints, original directed bit equalities and exact containment. -/
def ValidArithmetic.checkedEnclosure {packet : SourcePacket} (verified : ValidArithmetic packet) :
    IEEE.CheckedEnclosure packet.linear.residualUpper packet.residualEnclosure :=
  (IEEE.checkEnclosure packet.linear.residualUpper packet.residualEnclosure).get verified.2

theorem ValidArithmetic.directed_rounding {packet : SourcePacket} (verified : ValidArithmetic packet) :
    packet.residualEnclosure.Valid packet.linear.residualUpper := by
  have nonnegative := verified.1
  have nonnegativeBranch := not_lt.mpr nonnegative
  let checked := verified.checkedEnclosure
  exact ⟨nonnegative,
    by simpa only [IEEE.directedBits, if_neg nonnegativeBranch] using checked.lowerRounded,
    by simpa only [IEEE.directedBits, if_neg nonnegativeBranch] using checked.upperRounded⟩

theorem ValidArithmetic.residual_squared_le_outward_upper {packet : SourcePacket}
    (verified : ValidArithmetic packet) {eta radius : ℚ} (numeric : Valid packet.linear eta radius) :
    (∑ i, residual packet.linear.approximation i ^ 2) ≤ verified.checkedEnclosure.upper.rational ^ 2 :=
  numeric.2.2.2.1.trans (pow_le_pow_left₀ verified.1 verified.checkedEnclosure.containment.2 2)

def decodeIEEEPacket (bits : Nat) (value : Value) : Option SourcePacket := do
  let fields ← object? ["format", "operator", "rhs", "candidate", "stability", "residual",
    "arithmetic", "preconditioner", "error_channels", "qoi", "resource_bounds"] value
  literal? "scicert-solver-certificate/0.1" (← field? fields "format")
  let approximation ← decodeApproximation bits fields
  let stability ← decodeStability bits (← field? fields "stability")
  let residual ← object? ["norm", "upper"] (← field? fields "residual")
  literal? "euclidean/v1" (← field? residual "norm")
  let upper ← rational? bits (← field? residual "upper")
  let arithmetic ← object? ["model", "outward_rounding", "residual_upper_enclosure"]
    (← field? fields "arithmetic")
  literal? "exact-rational/v1" (← field? arithmetic "model")
  literal? "finite-ieee-enclosure/v1" (← field? arithmetic "outward_rounding")
  let enclosure ← IEEEResidual.decodeEnclosure (← field? arithmetic "residual_upper_enclosure")
  decodePreconditioner (← field? fields "preconditioner")
  decodeErrorChannels bits (← field? fields "error_channels")
  decodeResourceBounds (← field? fields "resource_bounds")
  some ⟨⟨approximation, stability, upper⟩, enclosure⟩

def IEEEMeaning (packet request : List UInt8) (limits : Limits) (bits : Nat) (requested : Claim) : Prop :=
  ∃ source goal data eta,
    Grammar.ByteDocument packet source ∧ Grammar.Admissible limits packet source ∧
    decodeIEEEPacket bits source = some data ∧
    Grammar.ByteDocument request goal ∧ Grammar.Admissible limits request goal ∧
    decodeClaim bits goal = some requested ∧ data.linear.approximation = requested.approximation ∧
    Valid data.linear eta requested.radius ∧ ValidArithmetic data

structure IEEEOriginalCertificate (packet request : List UInt8) (limits : Limits)
    (bits : Nat) (requested : Claim) where
  data : SourcePacket
  eta : ℚ
  packet_decoded : decodeBytes (decodeIEEEPacket bits) packet limits = some data
  request_decoded : decodeBytes (decodeClaim bits) request limits = some requested
  exact_problem : data.linear.approximation = requested.approximation
  numeric_valid : Valid data.linear eta requested.radius
  arithmetic_valid : ValidArithmetic data

theorem IEEEOriginalCertificate.source_meaning {packet request limits bits requested}
    (certificate : IEEEOriginalCertificate packet request limits bits requested) :
    IEEEMeaning packet request limits bits requested := by
  obtain ⟨source, grammar, resources, decoded⟩ := decodeBytes_sound certificate.packet_decoded
  obtain ⟨goal, goalGrammar, goalResources, goalDecoded⟩ := decodeBytes_sound certificate.request_decoded
  exact ⟨source, goal, certificate.data, certificate.eta, grammar, resources, decoded,
    goalGrammar, goalResources, goalDecoded, certificate.exact_problem, certificate.numeric_valid,
    certificate.arithmetic_valid⟩

theorem ieee_meaning_sound {packet request limits bits requested}
    (meaning : IEEEMeaning packet request limits bits requested) : requested.denotation := by
  obtain ⟨_, _, data, eta, _, _, _, _, _, _, exact, valid, _⟩ := meaning
  have same : requested = ⟨data.linear.approximation, requested.radius⟩ := by
    cases requested
    simp_all
  rw [same]
  exact claim_sound data.linear eta _ valid

theorem IEEEOriginalCertificate.sound {packet request limits bits requested}
    (certificate : IEEEOriginalCertificate packet request limits bits requested) :
    IEEEMeaning packet request limits bits requested ∧ requested.denotation :=
  ⟨certificate.source_meaning, ieee_meaning_sound certificate.source_meaning⟩

#print axioms IEEEOriginalCertificate.source_meaning
#print axioms ValidArithmetic.directed_rounding
#print axioms ValidArithmetic.residual_squared_le_outward_upper
#print axioms ieee_meaning_sound
#print axioms IEEEOriginalCertificate.sound
end GeoLean.General.SolverSource

import GeoLean.Validation.QuantitativeValidationSource

namespace GeoLean.QuantitativeCovarianceFixture

open GeoLean.Wire
open GeoLean.Validation.QuantitativeValidationSource

private def raw (text : String) := text.toUTF8.data.toList
private def limits : Limits := {bytes := 65536}

private def native (bytes : List UInt8) : Option (Σ matrix, CheckedCovariance matrix) :=
  Fields.decodeBytes decodeCheckedCovariance bytes limits

private def positive (bytes : List UInt8) (diagonal : List ℚ) : Bool :=
  match native bytes with
  | none => false
  | some ⟨_, checked⟩ =>
    match checked.witness with
    | .positive _ => decide (checked.factors.diagonal = diagonal)
    | .singular _ _ => false

private def singular (bytes : List UInt8) (diagonal direction : List ℚ) : Bool :=
  match native bytes with
  | none => false
  | some ⟨_, checked⟩ =>
    match checked.witness with
    | .positive _ => false
    | .singular found _ => decide (checked.factors.diagonal = diagonal ∧ found = direction)

private def positiveBytes := raw (include_str "../../fixtures/quantitative_covariance/correlated-positive.json")
private def rankOneBytes := raw (include_str "../../fixtures/quantitative_covariance/correlated-rank-one.json")
private def leadingZeroBytes := raw (include_str "../../fixtures/quantitative_covariance/leading-zero.json")
private def interiorZeroBytes := raw (include_str "../../fixtures/quantitative_covariance/interior-zero.json")
private def denseBytes := raw (include_str "../../fixtures/quantitative_covariance/dense-singular.json")
private def zeroBytes := raw (include_str "../../fixtures/quantitative_covariance/scalar-zero.json")
private def dimensionBytes := raw (include_str "../../fixtures/quantitative_covariance/dimension-limit.json")
private def assessmentBytes := raw (include_str "../../fixtures/quantitative_covariance/assessment.json")

#guard positive positiveBytes [2, 3/2]
#guard singular rankOneBytes [4, 0] [-1/2, 1]
#guard singular leadingZeroBytes [0, 1] [1, 0]
#guard singular interiorZeroBytes [1, 0, 3] [0, 1, 0]
#guard singular denseBytes [2, 1/2, 0] [-3, 4, 1]
#guard singular zeroBytes [0] [1]
#guard positive dimensionBytes (List.replicate 16 1)

private def admitsAssessment : Bool :=
  match Fields.decodeBytes decodeValidPacket assessmentBytes limits with
  | none => false
  | some checked =>
    decide (checked.calibration.covariance.matrix = [[2, 1], [1, 2]] ∧
      checked.calibration.covariance.definiteness = .positiveDefinite ∧
      checked.validation.covariance.matrix = [[2, 1, 2], [1, 1, -1], [2, -1, 10]] ∧
      checked.validation.covariance.definiteness = .positiveSemidefiniteSingular ∧ decision checked = .openOutcome)

#guard admitsAssessment

theorem dense_singular_fixture_retains_exact_direction :
    NullDirectionValid [[2, 1, 2], [1, 1, -1], [2, -1, 10]] [-3, 4, 1] := by
  decide +kernel

#print axioms dense_singular_fixture_retains_exact_direction

end GeoLean.QuantitativeCovarianceFixture

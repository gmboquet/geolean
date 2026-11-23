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

private def refusesMatrix (bytes : List UInt8) : Bool := (native bytes).isNone

private def refusesAssessment (bytes : List UInt8) : Bool := (Fields.decodeBytes decodeValidPacket bytes limits).isNone

-- symmetric-indefinite
#guard refusesMatrix (raw (include_str "../../fixtures/quantitative_covariance/controls/symmetric-indefinite.json"))

-- asymmetric
#guard refusesMatrix (raw (include_str "../../fixtures/quantitative_covariance/controls/asymmetric.json"))

-- negative-variance
#guard refusesMatrix (raw (include_str "../../fixtures/quantitative_covariance/controls/negative-variance.json"))

-- coupled-leading-zero
#guard refusesMatrix (raw (include_str "../../fixtures/quantitative_covariance/controls/coupled-leading-zero.json"))

-- coupled-later-zero
#guard refusesMatrix (raw (include_str "../../fixtures/quantitative_covariance/controls/coupled-later-zero.json"))

-- ragged
#guard refusesMatrix (raw (include_str "../../fixtures/quantitative_covariance/controls/ragged.json"))

-- empty
#guard refusesMatrix (raw (include_str "../../fixtures/quantitative_covariance/controls/empty.json"))

-- above-dimension-limit
#guard refusesMatrix (raw (include_str "../../fixtures/quantitative_covariance/controls/above-dimension-limit.json"))

-- division-by-zero-text
#guard refusesMatrix (raw (include_str "../../fixtures/quantitative_covariance/controls/division-by-zero-text.json"))

-- invalid-calibration
#guard refusesAssessment (raw (include_str "../../fixtures/quantitative_covariance/controls/invalid-calibration.json"))

-- invalid-held-out
#guard refusesAssessment (raw (include_str "../../fixtures/quantitative_covariance/controls/invalid-held-out.json"))

-- negative-held-out-variance
#guard refusesAssessment (raw (include_str "../../fixtures/quantitative_covariance/controls/negative-held-out-variance.json"))

private def adverseAssessment := raw (include_str "../../fixtures/quantitative_covariance/controls/contradictory-assessment.json")

-- preserved-contradictory-assessment
#guard (Fields.decodeBytes decodeValidPacket adverseAssessment limits).map decision == some .rejected

-- exact-negative-pivot
#guard (checkCovarianceFactors [[1, 2], [2, 1]] ⟨[[1, 0], [2, 1]], [1, -3]⟩).isNone

-- wrong-factor-reconstruction
#guard (checkCovarianceFactors [[2, 1], [1, 2]] ⟨[[1, 0], [1/2, 1]], [2, 1]⟩).isNone

-- nonunit-factor
#guard (checkCovarianceFactors [[4, 0], [0, 1]] ⟨[[2, 0], [0, 1]], [1, 1]⟩).isNone

-- nonlower-factor
#guard (checkCovarianceFactors [[2, 1], [1, 1]] ⟨[[1, 1], [0, 1]], [1, 1]⟩).isNone

-- incomplete-factor
#guard (checkCovarianceFactors [[2, 1], [1, 2]] ⟨[[1, 0], [1/2, 1]], [2]⟩).isNone

-- foreign-null-direction
#guard !decide (NullDirectionValid [[4, 2], [2, 1]] [1, 0])

-- zero-null-direction
#guard !decide (NullDirectionValid [[4, 2], [2, 1]] [0, 0])

end GeoLean.QuantitativeCovarianceFixture

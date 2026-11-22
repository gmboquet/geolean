import GeoLean.Scientific.UnitScale
import GeoLean.Scientific.DimensionSource

namespace GeoLean.Scientific.UnitScaleSource
open GeoLean.Wire GeoLean.Wire.Fields

def integerPower? : Value → Option Int
  | .integer n => if -4096≤n ∧ n≤4096 then some n else none
  | _ => none

def witness? (value : Value) : Option UnitScale.Witness := do
  let f ← object? ["degree","powers"] value
  let degree ← natural? 4096 (← field? f "degree")
  let powers ← array? integerPower? (← field? f "powers")
  if powers.length=7 then some ⟨degree,fun i => powers.getD i.val 0⟩ else none

def claim? (bits : Nat) (value : Value) : Option UnitScale.Claim := do
  let f ← object? ["format","bases","dimension","lower","upper"] value
  literal? "scicert-unit-scale-claim/0.1" (← field? f "format")
  some ⟨← DimensionSource.exponents? bits (← field? f "bases"),
    ← DimensionSource.exponents? bits (← field? f "dimension"),
    ← rational? (min bits 256) (← field? f "lower"),← rational? (min bits 256) (← field? f "upper")⟩

/-- Exact original fields and rational denotations for a unit-scale enclosure. -/
def ExactClaim (bits : Nat) (input : Value) (claim : UnitScale.Claim) : Prop :=
  ∃ fields bases dimension lower upper,
    input = .object fields ∧
    List.Perm (fields.map Prod.fst) ["format", "bases", "dimension", "lower", "upper"] ∧
    field? fields "format" = some (.string "scicert-unit-scale-claim/0.1") ∧
    field? fields "bases" = some bases ∧ DimensionSource.ExactExponents bits bases claim.bases ∧
    field? fields "dimension" = some dimension ∧
      DimensionSource.ExactExponents bits dimension claim.dimension ∧
    field? fields "lower" = some lower ∧
      DimensionSource.RationalField (min bits 256) lower claim.lower ∧
    field? fields "upper" = some upper ∧
      DimensionSource.RationalField (min bits 256) upper claim.upper

set_option maxHeartbeats 1500000 in
/-- The decoded claim preserves its original enclosure and both axis declarations. -/
theorem claim_exact {bits input result} :
    claim? bits input = some result ↔ ExactClaim bits input result := by
  cases input with
  | object fields =>
    by_cases keys : List.Perm (fields.map Prod.fst) ["format", "bases", "dimension", "lower", "upper"]
    · constructor
      · intro accepted
        unfold claim? at accepted
        obtain ⟨actualFields, readFields, checked⟩ := Option.bind_eq_some_iff.mp accepted
        have same : fields = actualFields := by simpa [object?, keys] using readFields
        subst actualFields
        obtain ⟨format, readFormat, checked⟩ := Option.bind_eq_some_iff.mp checked
        obtain ⟨_, validFormat, checked⟩ := Option.bind_eq_some_iff.mp checked
        have originalFormat : format = .string "scicert-unit-scale-claim/0.1" := by
          cases format with
          | string text =>
            by_cases same : text = "scicert-unit-scale-claim/0.1"
            · subst text
              rfl
            · simp [literal?, same] at validFormat
          | _ => cases validFormat
        obtain ⟨bases, readBases, checked⟩ := Option.bind_eq_some_iff.mp checked
        obtain ⟨_, decodedBases, checked⟩ := Option.bind_eq_some_iff.mp checked
        obtain ⟨dimension, readDimension, checked⟩ := Option.bind_eq_some_iff.mp checked
        obtain ⟨_, decodedDimension, checked⟩ := Option.bind_eq_some_iff.mp checked
        obtain ⟨lower, readLower, checked⟩ := Option.bind_eq_some_iff.mp checked
        obtain ⟨_, decodedLower, checked⟩ := Option.bind_eq_some_iff.mp checked
        obtain ⟨upper, readUpper, checked⟩ := Option.bind_eq_some_iff.mp checked
        obtain ⟨_, decodedUpper, checked⟩ := Option.bind_eq_some_iff.mp checked
        cases checked
        exact ⟨fields, bases, dimension, lower, upper, rfl, keys, originalFormat ▸ readFormat,
          readBases, DimensionSource.exponents_exact.mp decodedBases,
          readDimension, DimensionSource.exponents_exact.mp decodedDimension,
          readLower, DimensionSource.rationalField_exact.mp decodedLower,
          readUpper, DimensionSource.rationalField_exact.mp decodedUpper⟩
      · rintro ⟨_, bases, dimension, lower, upper, same, _, format, basesField, decodedBases,
          dimensionField, decodedDimension, lowerField, decodedLower, upperField, decodedUpper⟩
        cases same
        cases result
        simp [claim?, object?, keys, format, literal?, basesField, dimensionField, lowerField, upperField,
          DimensionSource.exponents_exact.mpr decodedBases, DimensionSource.exponents_exact.mpr decodedDimension,
          DimensionSource.rationalField_exact.mpr decodedLower, DimensionSource.rationalField_exact.mpr decodedUpper]
    · simp [claim?, object?, keys, ExactClaim]
  | _ => simp [claim?, object?, ExactClaim]

#print axioms claim_exact

end GeoLean.Scientific.UnitScaleSource

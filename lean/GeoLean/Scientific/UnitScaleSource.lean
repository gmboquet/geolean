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

private theorem integerPower_exact {input result} :
    integerPower? input = some result ↔ input = .integer result ∧ -4096 ≤ result ∧ result ≤ 4096 := by
  cases input <;> simp [integerPower?]
  case integer n =>
    constructor
    · rintro ⟨bounds, rfl⟩
      exact ⟨rfl, bounds⟩
    · rintro ⟨rfl, bounds⟩
      exact ⟨bounds, rfl⟩

/-- Original degree and ordered power evidence for a root witness. -/
def ExactWitness (input : Value) (witness : UnitScale.Witness) : Prop :=
  ∃ (fields : List (String × Value)) (powers : List Int), input = .object fields ∧ List.Perm (fields.map Prod.fst) ["degree", "powers"] ∧
    field? fields "degree" = some (.integer (Int.ofNat witness.degree)) ∧ witness.degree ≤ 4096 ∧
    field? fields "powers" = some (.array (powers.map Value.integer)) ∧
    (∀ power ∈ powers, -4096 ≤ power ∧ power ≤ 4096) ∧
    ∃ length : powers.length = 7, ∀ axis : Fin 7,
      witness.powers axis = powers[axis.val]'(by rw [length]; exact axis.isLt)

set_option maxHeartbeats 1500000 in
/-- The decoded witness retains its exact bounded original degree and powers. -/
theorem witness_exact {input result} :
    witness? input = some result ↔ ExactWitness input result := by
  cases input with
  | object fields =>
    by_cases keys : List.Perm (fields.map Prod.fst) ["degree", "powers"]
    · constructor
      · intro accepted
        unfold witness? at accepted
        obtain ⟨actual, readFields, checked⟩ := Option.bind_eq_some_iff.mp accepted
        have same : fields = actual := by simpa [object?, keys] using readFields
        subst actual
        obtain ⟨degreeValue, readDegree, checked⟩ := Option.bind_eq_some_iff.mp checked
        obtain ⟨degree, decodedDegree, checked⟩ := Option.bind_eq_some_iff.mp checked
        obtain ⟨original, readPowers, checked⟩ := Option.bind_eq_some_iff.mp checked
        obtain ⟨powers, decodedPowers, built⟩ := Option.bind_eq_some_iff.mp checked
        cases original with
        | array powerInputs =>
          obtain ⟨powerSource, bounds⟩ :=
            (Fields.mapM_exact_encoding integerPower_exact powerInputs powers).mp decodedPowers
          obtain ⟨degreeSource, degreeBound⟩ := Fields.natural_exact.mp decodedDegree
          split at built
          · rename_i length
            cases built
            refine ⟨fields, powers, rfl, keys, degreeSource ▸ readDegree, degreeBound,
              powerSource ▸ readPowers, bounds, length, ?_⟩
            intro axis
            have bound : axis.val < powers.length := by rw [length]; exact axis.isLt
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem bound]
          · contradiction
        | _ => contradiction
      · rintro ⟨_, powers, same, _, degreeField, degreeBound, powerField, bounds, length, axes⟩
        cases same
        have parsed :
            array? integerPower? (.array (powers.map Value.integer)) = some powers :=
          (Fields.mapM_exact_encoding integerPower_exact _ _).mpr ⟨rfl, bounds⟩
        have mapEq : (fun axis : Fin 7 => powers.getD axis.val 0) = result.powers := by
          funext axis
          have bound : axis.val < powers.length := by rw [length]; exact axis.isLt
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem bound]
          exact (axes axis).symm
        have degreeExact : natural? 4096 (.integer (Int.ofNat result.degree)) = some result.degree :=
          Fields.natural_exact.mpr ⟨rfl, degreeBound⟩
        unfold witness?
        refine Option.bind_eq_some_iff.mpr ⟨fields, by simp [object?, keys], ?_⟩
        refine Option.bind_eq_some_iff.mpr ⟨_, degreeField, ?_⟩
        refine Option.bind_eq_some_iff.mpr ⟨_, degreeExact, ?_⟩
        refine Option.bind_eq_some_iff.mpr ⟨_, powerField, ?_⟩
        refine Option.bind_eq_some_iff.mpr ⟨_, parsed, ?_⟩
        rw [if_pos length, mapEq]
    · simp [witness?, object?, keys, ExactWitness]
  | _ => simp [witness?, object?, ExactWitness]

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

/-- The verified source documents and root equations prove the model-defined scale enclosure. -/
theorem originalDocuments_sound {bits claimBytes witnessBytes claimLimits witnessLimits claim witness}
    (claimAccepted : decodeBytes (claim? bits) claimBytes claimLimits = some claim)
    (witnessAccepted : decodeBytes witness? witnessBytes witnessLimits = some witness)
    (valid : claim.Valid witness) :
    (∃ claimInput, Grammar.ByteDocument claimBytes claimInput ∧
      Grammar.Admissible claimLimits claimBytes claimInput ∧ ExactClaim bits claimInput claim) ∧
    (∃ witnessInput, Grammar.ByteDocument witnessBytes witnessInput ∧
      Grammar.Admissible witnessLimits witnessBytes witnessInput ∧ ExactWitness witnessInput witness) ∧
    claim.denotation := by
  obtain ⟨claimInput, claimDocument, claimAdmissible, decodedClaim⟩ := decodeBytes_sound claimAccepted
  obtain ⟨witnessInput, witnessDocument, witnessAdmissible, decodedWitness⟩ := decodeBytes_sound witnessAccepted
  exact ⟨⟨claimInput, claimDocument, claimAdmissible, claim_exact.mp decodedClaim⟩,
    ⟨witnessInput, witnessDocument, witnessAdmissible, witness_exact.mp decodedWitness⟩,
    claim.sound witness valid⟩

#print axioms witness_exact
#print axioms claim_exact
#print axioms originalDocuments_sound

end GeoLean.Scientific.UnitScaleSource

import GeoLean.Scientific.Measures
import GeoLean.Scientific.MeasureCalculation
import GeoLean.Wire.Fields
import GeoLean.Wire.GrammarCompleteness
import GeoLean.Scientific.DimensionSource

namespace GeoLean.Scientific.MeasureSource
open GeoLean.Wire GeoLean.Wire.Fields Measures

private def readAxis : GeoLean.Wire.Value → Option Int
  | .integer exponent => if -127 ≤ exponent ∧ exponent ≤ 127 then some exponent else none
  | _ => none

def dimension? (value : GeoLean.Wire.Value) : Option GeoLean.Dimension := do
  let exponents ← array? readAxis value
  if exponents.length = 7 then
    some ⟨exponents[0]?.getD 0,exponents[1]?.getD 0,exponents[2]?.getD 0,
      exponents[3]?.getD 0,exponents[4]?.getD 0,exponents[5]?.getD 0,exponents[6]?.getD 0⟩
  else none

private theorem readAxis_exact {input exponent} :
    readAxis input = some exponent ↔ input = .integer exponent ∧ -127 ≤ exponent ∧ exponent ≤ 127 := by
  cases input <;> simp [readAxis]
  case integer number =>
    constructor
    · rintro ⟨bounds, rfl⟩
      exact ⟨rfl, bounds⟩
    · rintro ⟨rfl, bounds⟩
      exact ⟨bounds, rfl⟩

private theorem integerWire_from_accepted_axes {axes : List Int} (length : axes.length = 7) :
    Dimensions.integerWire ⟨axes[0]?.getD 0, axes[1]?.getD 0, axes[2]?.getD 0,
      axes[3]?.getD 0, axes[4]?.getD 0, axes[5]?.getD 0, axes[6]?.getD 0⟩ = axes := by
  apply List.ext_getElem (by simp [Dimensions.integerWire, length])
  intro index inside original
  have bounded : index < 7 := by simpa [length] using original
  interval_cases index <;>
    simp [Dimensions.integerWire, List.getElem?_eq_getElem original]

/-- Every admitted legacy measure dimension has the original bounded integer axes. -/
theorem integerDimension_exact {input dimension} :
    dimension? input = some dimension ↔
      input = .array ((Dimensions.integerWire dimension).map GeoLean.Wire.Value.integer) ∧
        Dimensions.integerWireBounded dimension := by
  constructor
  · intro decoded
    unfold dimension? at decoded
    obtain ⟨axes, selected, checked⟩ := Option.bind_eq_some_iff.mp decoded
    cases input <;> try contradiction
    case array inputs =>
      have original := (Fields.mapM_exact_encoding readAxis_exact inputs axes).mp selected
      split at checked
      · rename_i length
        cases checked
        simp only [Dimensions.integerWireBounded, integerWire_from_accepted_axes length]
        exact ⟨congrArg GeoLean.Wire.Value.array original.1, original.2⟩
      · contradiction
  · rintro ⟨rfl, bounded⟩
    have decoded := (Fields.mapM_exact_encoding readAxis_exact
      ((Dimensions.integerWire dimension).map GeoLean.Wire.Value.integer)
      (Dimensions.integerWire dimension)).mpr ⟨rfl, bounded⟩
    unfold dimension?
    apply Option.bind_eq_some_iff.mpr
    refine ⟨Dimensions.integerWire dimension, decoded, ?_⟩
    cases dimension
    rfl

/-- Interpret the admitted legacy axes in the shared rational dimension space. -/
def canonicalDimension? (input : GeoLean.Wire.Value) : Option Dimensions.Exponents :=
  Dimensions.embed <$> dimension? input

theorem canonicalDimension_exact {input result} :
    canonicalDimension? input = some result ↔
      ∃ dimension, input = .array ((Dimensions.integerWire dimension).map GeoLean.Wire.Value.integer) ∧
        Dimensions.integerWireBounded dimension ∧ Dimensions.embed dimension = result := by
  simp [canonicalDimension?, Option.map_eq_some_iff, integerDimension_exact, and_assoc]

theorem canonicalDimension_source_unique {first second result}
    (left : canonicalDimension? first = some result) (right : canonicalDimension? second = some result) :
    first = second := by
  obtain ⟨firstDimension, firstAxes, _, firstCanonical⟩ := canonicalDimension_exact.mp left
  obtain ⟨secondDimension, secondAxes, _, secondCanonical⟩ := canonicalDimension_exact.mp right
  have same := Dimensions.embed_injective (firstCanonical.trans secondCanonical.symm)
  exact firstAxes.trans (same ▸ secondAxes).symm

/-- The bounded byte decoder selects the canonical rational image of the
ordered integer axes in the original grammar document. -/
theorem canonicalDimension_bytes_exact {bytes limits result} :
    Fields.decodeBytes canonicalDimension? bytes limits = some result ↔
      ∃ dimension,
        let document := Value.array ((Dimensions.integerWire dimension).map Value.integer)
        Grammar.ByteDocument bytes document ∧ Grammar.Admissible limits bytes document ∧
          Dimensions.integerWireBounded dimension ∧ Dimensions.embed dimension = result := by
  constructor
  · intro decoded
    obtain ⟨document, grammar, admissible, selected⟩ := Fields.decodeBytes_sound decoded
    obtain ⟨dimension, rfl, bounded, canonical⟩ := canonicalDimension_exact.mp selected
    exact ⟨dimension, grammar, admissible, bounded, canonical⟩
  · rintro ⟨dimension, grammar, admissible, bounded, canonical⟩
    unfold Fields.decodeBytes
    rw [Grammar.decoder_complete _ _ _ grammar admissible]
    exact canonicalDimension_exact.mpr ⟨dimension, rfl, bounded, canonical⟩

def type? (value : GeoLean.Wire.Value) : Option Ty := do
  match value with
  | .object fields =>
    match ← field? fields "kind" with
    | .string "difference" =>
      let f ← object? ["kind","dimension"] value
      some (.difference (← dimension? (← field? f "dimension")))
    | .string "point" =>
      let f ← object? ["kind","dimension","origin"] value
      let dim ← dimension? (← field? f "dimension")
      match ← field? f "origin" with
      | .string origin => if digestSyntax origin then some (.point dim origin) else none
      | _ => none
    | _ => none
  | _ => none

/-- Original field evidence for a difference or a nominal affine point. -/
def ExactMeasureType (input : GeoLean.Wire.Value) : Ty → Prop
  | .difference dimension =>
    ∃ fields, input = .object fields ∧ List.Perm (fields.map Prod.fst) ["kind", "dimension"] ∧
      field? fields "kind" = some (.string "difference") ∧
      field? fields "dimension" =
        some (.array ((Dimensions.integerWire dimension).map GeoLean.Wire.Value.integer)) ∧
      Dimensions.integerWireBounded dimension
  | .point dimension origin =>
    ∃ fields, input = .object fields ∧ List.Perm (fields.map Prod.fst) ["kind", "dimension", "origin"] ∧
      field? fields "kind" = some (.string "point") ∧
      field? fields "dimension" =
        some (.array ((Dimensions.integerWire dimension).map GeoLean.Wire.Value.integer)) ∧
      field? fields "origin" = some (.string origin) ∧
      Dimensions.integerWireBounded dimension ∧ Measures.digestSyntax origin = true

/-- A difference retains the exact original kind and bounded dimensions. -/
theorem differenceType_exact {input dimension} :
    type? input = some (.difference dimension) ↔ ExactMeasureType input (.difference dimension) := by
  unfold ExactMeasureType
  cases input with
  | object fields =>
    cases tag : field? fields "kind" with
    | none => simp [type?, tag]
    | some tagValue =>
      cases tagValue with
      | string kind =>
        by_cases difference : kind = "difference"
        · subst kind
          by_cases keys : List.Perm (fields.map Prod.fst) ["kind", "dimension"]
          · simp [type?, tag, object?, keys, Option.bind_eq_some_iff, integerDimension_exact]
          · simp [type?, tag, object?, keys]
        · by_cases point : kind = "point"
          · subst kind
            simp [type?, tag, Option.bind_eq_some_iff]
            intro _ _ _ _ _ _ value _
            cases value <;> simp
          · simp [type?, tag, difference, point]
      | _ => simp [type?, tag]
  | _ => simp [type?]

/-- A point also retains its exact original nominal origin. -/
theorem pointType_exact {input dimension origin} :
    type? input = some (.point dimension origin) ↔ ExactMeasureType input (.point dimension origin) := by
  unfold ExactMeasureType
  cases input with
  | object fields =>
    cases tag : field? fields "kind" with
    | none => simp [type?, tag]
    | some tagValue =>
      cases tagValue with
      | string kind =>
        by_cases point : kind = "point"
        · subst kind
          by_cases keys : List.Perm (fields.map Prod.fst) ["kind", "dimension", "origin"]
          · cases originRead : field? fields "origin" with
            | none => simp [type?, tag, object?, keys, originRead]
            | some originValue =>
              cases originValue with
              | string readOrigin =>
                by_cases valid : Measures.digestSyntax readOrigin = true
                · simp [type?, tag, object?, keys, originRead, valid, Option.bind_eq_some_iff,
                    integerDimension_exact]
                  intro _
                  constructor
                  · rintro ⟨bounded, rfl⟩
                    exact ⟨rfl, bounded, valid⟩
                  · rintro ⟨rfl, bounded, _⟩
                    exact ⟨bounded, rfl⟩
                · simp [type?, tag, object?, keys, originRead, valid]
                  intro _ same _
                  subst origin
                  simpa using valid
              | _ => simp [type?, tag, object?, keys, originRead]
          · simp [type?, object?, tag, keys]
        · by_cases difference : kind = "difference"
          · subst kind
            simp [type?, tag, Option.bind_eq_some_iff]
          · simp [type?, tag, difference, point]
      | _ => simp [type?, tag]
  | _ => simp [type?]

/-- Measure type admission is equivalent to the original field evidence. -/
theorem measureType_exact {input result} :
    type? input = some result ↔ ExactMeasureType input result := by
  cases result
  · exact differenceType_exact
  · exact pointType_exact

def unit? (bits : Nat) (value : GeoLean.Wire.Value) : Option Measures.Unit := do
  let f ← object? ["type","scale","offset"] value
  let type ← type? (← field? f "type")
  let scale ← rational? bits (← field? f "scale")
  let offset ← rational? bits (← field? f "offset")
  let unit : Measures.Unit := ⟨type,scale,offset⟩
  if unit.Valid then some unit else none

/-- Exact original field evidence for a point or difference unit. -/
def ExactUnit (bits : Nat) (input : GeoLean.Wire.Value) (unit : Measures.Unit) : Prop :=
  ∃ fields originalType originalScale originalOffset,
    input = .object fields ∧ List.Perm (fields.map Prod.fst) ["type", "scale", "offset"] ∧
    field? fields "type" = some originalType ∧ ExactMeasureType originalType unit.type ∧
    field? fields "scale" = some originalScale ∧
    DimensionSource.RationalField bits originalScale unit.scale ∧
    field? fields "offset" = some originalOffset ∧
    DimensionSource.RationalField bits originalOffset unit.offset ∧
    unit.Valid

theorem affineUnit_exact {bits input result} :
    unit? bits input = some result ↔ ExactUnit bits input result := by
  cases input with
  | object fields =>
    by_cases keys : List.Perm (fields.map Prod.fst) ["type", "scale", "offset"]
    · constructor
      · intro checked
        unfold unit? at checked
        obtain ⟨actualFields, selectedFields, accepted⟩ := Option.bind_eq_some_iff.mp checked
        have sameFields : fields = actualFields := by simpa [object?, keys] using selectedFields
        subst actualFields
        obtain ⟨originalType, typeField, accepted⟩ := Option.bind_eq_some_iff.mp accepted
        obtain ⟨ty, checkedType, accepted⟩ := Option.bind_eq_some_iff.mp accepted
        obtain ⟨originalScale, scaleField, accepted⟩ := Option.bind_eq_some_iff.mp accepted
        obtain ⟨scale, checkedScale, accepted⟩ := Option.bind_eq_some_iff.mp accepted
        obtain ⟨originalOffset, offsetField, accepted⟩ := Option.bind_eq_some_iff.mp accepted
        obtain ⟨offset, checkedOffset, accepted⟩ := Option.bind_eq_some_iff.mp accepted
        dsimp only at accepted
        split at accepted
        · rename_i valid
          cases accepted
          exact ⟨fields, originalType, originalScale, originalOffset, rfl, keys, typeField, measureType_exact.mp checkedType,
            scaleField, DimensionSource.rationalField_exact.mp checkedScale, offsetField, DimensionSource.rationalField_exact.mp checkedOffset, valid⟩
        · contradiction
      · rintro ⟨_, originalType, originalScale, originalOffset, same, _, typeField, checkedType,
              scaleField, scaleText, offsetField, offsetText, valid⟩
        cases same
        cases result
        simp [unit?, object?, keys, typeField, measureType_exact.mpr checkedType, scaleField, DimensionSource.rationalField_exact.mpr scaleText,
          offsetField, DimensionSource.rationalField_exact.mpr offsetText, valid]
    · simp [unit?, object?, keys, ExactUnit]
  | _ => simp [unit?, object?, ExactUnit]


/-- Original bytes, resource limits and exact field meanings select the same unit. -/
theorem affineUnitBytes_exact {bits bytes limits result} :
    Fields.decodeBytes (unit? bits) bytes limits = some result ↔
      ∃ input, Grammar.ByteDocument bytes input ∧ Grammar.Admissible limits bytes input ∧
        ExactUnit bits input result := by
  constructor
  · intro accepted
    obtain ⟨input, document, admissible, decoded⟩ := Fields.decodeBytes_sound accepted
    exact ⟨input, document, admissible, affineUnit_exact.mp decoded⟩
  · rintro ⟨input, document, admissible, original⟩
    have parsed := Grammar.decoder_complete _ _ _ document admissible
    simpa [Fields.decodeBytes, parsed] using affineUnit_exact.mpr original

theorem decodedUnit_valid {bits input unit} (decoded : unit? bits input = some unit) : unit.Valid := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, valid⟩ := affineUnit_exact.mp decoded
  exact valid

/-- The reference conversion is invertible for a decoded valid unit. -/
theorem decodedUnit_reference_roundtrip {bits input unit} (decoded : unit? bits input = some unit) :
    (∀ reading : Measures.Reading unit ℝ,
      Measures.fromReference unit (Measures.toReference unit reading) = reading) ∧
    (∀ value : Measures.Value unit.type ℝ,
      Measures.toReference unit (Measures.fromReference unit value) = value) :=
  ⟨Measures.from_to_reference unit (decodedUnit_valid decoded),
    Measures.to_from_reference unit (decodedUnit_valid decoded)⟩

/-- A decoded difference uses scale alone in its reference reading. -/
theorem decodedDifference_reference_scale {bits input unit dimension}
    (decoded : unit? bits input = some unit) (difference : unit.type = .difference dimension)
    (reading : Measures.Reading unit ℝ) :
    (Measures.toReference unit reading).value = (unit.scale : ℝ) * reading.value := by
  have offset : unit.offset = 0 := by
    simpa [difference] using (decodedUnit_valid decoded).2.2
  simp [Measures.toReference, offset]

def datum? (bits : Nat) (value : GeoLean.Wire.Value) : Option MeasureCalculation.Datum := do
  let f ← object? ["unit","value"] value
  some ⟨← unit? bits (← field? f "unit"),← rational? bits (← field? f "value")⟩

/-- Exact source fields for the typed unit and original rational reading. -/
def ExactDatum (bits : Nat) (input : GeoLean.Wire.Value) (datum : MeasureCalculation.Datum) : Prop :=
  ∃ fields originalUnit originalReading,
    input = .object fields ∧ List.Perm (fields.map Prod.fst) ["unit", "value"] ∧
    field? fields "unit" = some originalUnit ∧ ExactUnit bits originalUnit datum.unit ∧
    field? fields "value" = some originalReading ∧
      DimensionSource.RationalField bits originalReading datum.value

theorem datum_exact {bits input result} :
    datum? bits input = some result ↔ ExactDatum bits input result := by
  cases input with
  | object fields =>
    by_cases keys : List.Perm (fields.map Prod.fst) ["unit", "value"]
    · constructor
      · intro accepted
        unfold datum? at accepted
        obtain ⟨actualFields, readFields, checked⟩ := Option.bind_eq_some_iff.mp accepted
        have selected : fields = actualFields := by simpa [object?, keys] using readFields
        subst actualFields
        obtain ⟨originalUnit, unitField, checked⟩ := Option.bind_eq_some_iff.mp checked
        obtain ⟨_, readUnit, checked⟩ := Option.bind_eq_some_iff.mp checked
        obtain ⟨originalReading, readingField, checked⟩ := Option.bind_eq_some_iff.mp checked
        obtain ⟨_, readReading, built⟩ := Option.bind_eq_some_iff.mp checked
        cases built
        exact ⟨fields, originalUnit, originalReading, rfl, keys, unitField, affineUnit_exact.mp readUnit,
          readingField, DimensionSource.rationalField_exact.mp readReading⟩
      · rintro ⟨_, originalUnit, originalReading, selected, _, unitField, readUnit, readingField, readReading⟩
        cases selected
        cases result
        simp [datum?, object?, keys, unitField, affineUnit_exact.mpr readUnit,
          readingField, DimensionSource.rationalField_exact.mpr readReading]
    · simp [datum?, object?, keys, ExactDatum]
  | _ => simp [datum?, object?, ExactDatum]

/-- The selected reference reading uses the scale and offset of the admitted original datum. -/
theorem datum_reference_source {bits input result} (accepted : datum? bits input = some result) :
    ExactDatum bits input result ∧
      result.reference.value = (result.unit.scale : ℝ) * (result.value : ℝ) + (result.unit.offset : ℝ) :=
  ⟨datum_exact.mp accepted, rfl⟩

private def optionalDatum? (bits : Nat) : GeoLean.Wire.Value → Option (Option MeasureCalculation.Datum)
  | .null => some none
  | input => some <$> datum? bits input

/-- The null branch retains the original absent-operand value. -/
def ExactOptionalDatum (bits : Nat) (input : GeoLean.Wire.Value) :
    Option MeasureCalculation.Datum → Prop
  | none => input = .null
  | some value => ExactDatum bits input value

private theorem optionalDatum_exact {bits input result} :
    optionalDatum? bits input = some result ↔ ExactOptionalDatum bits input result := by
  cases result <;> cases input <;>
    simp [optionalDatum?, ExactOptionalDatum, Option.map_eq_some_iff, datum_exact, ExactDatum]

def operationName : Measures.Operator → String
  | .add => "add"
  | .sub => "sub"
  | .mul => "mul"
  | .div => "div"
  | .convert => "convert"

def operation? : GeoLean.Wire.Value → Option Measures.Operator
  | .string "add" => some Measures.Operator.add
  | .string "sub" => some Measures.Operator.sub
  | .string "mul" => some Measures.Operator.mul
  | .string "div" => some Measures.Operator.div
  | .string "convert" => some Measures.Operator.convert
  | _ => none

theorem operation_exact {input operation} :
    operation? input = some operation ↔ input = .string (operationName operation) := by
  fun_cases operation? input <;> cases operation <;> simp_all [operationName]

theorem operation_unknown {name : String} (unknown : ∀ operation, name ≠ operationName operation) :
    operation? (.string name) = none := by
  cases parsed : operation? (.string name) with
  | none => rfl
  | some operation =>
    exact False.elim (unknown operation (Value.string.inj (operation_exact.mp parsed)))

def calculation? (bits : Nat) (value : GeoLean.Wire.Value) : Option MeasureCalculation.Claim := do
  let fields ← object? ["format","operation","left","right","result"] value
  literal? "scicert-measure-calculation/0.1" (← field? fields "format")
  let operation ← operation? (← field? fields "operation")
  let left ← datum? bits (← field? fields "left")
  let right ← optionalDatum? bits (← field? fields "right")
  let result ← datum? bits (← field? fields "result")
  some ⟨operation, left, right, result⟩

/-- Selected original document fields for a typed affine calculation. -/
def ExactCalculation (bits : Nat) (input : GeoLean.Wire.Value)
    (result : MeasureCalculation.Claim) : Prop :=
  ∃ fields leftInput rightInput resultInput,
    object? ["format", "operation", "left", "right", "result"] input = some fields ∧
    field? fields "format" = some (.string "scicert-measure-calculation/0.1") ∧
    field? fields "operation" = some (.string (operationName result.operation)) ∧
    field? fields "left" = some leftInput ∧ ExactDatum bits leftInput result.left ∧
    field? fields "right" = some rightInput ∧ ExactOptionalDatum bits rightInput result.right ∧
    field? fields "result" = some resultInput ∧ ExactDatum bits resultInput result.result

set_option maxHeartbeats 1500000 in
/-- The selected operation and operands come from their exact original fields. -/
theorem calculation_original_source {bits input result}
    (accepted : calculation? bits input = some result) :
    ExactCalculation bits input result := by
  unfold calculation? at accepted
  obtain ⟨fields, readFields, read⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨format, readFormat, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_, checkedFormat, read⟩ := Option.bind_eq_some_iff.mp read
  have originalFormat : format = .string "scicert-measure-calculation/0.1" := by
    cases format with
    | string name =>
      by_cases same : name = "scicert-measure-calculation/0.1"
      · subst name
        rfl
      · simp [literal?, same] at checkedFormat
    | _ => cases checkedFormat
  obtain ⟨tag, tagField, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_, readOperation, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨leftInput, leftField, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_, readLeft, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨rightInput, rightField, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_, readRight, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨resultInput, resultField, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_, readResult, built⟩ := Option.bind_eq_some_iff.mp read
  cases built
  exact ⟨fields, leftInput, rightInput, resultInput, readFields, originalFormat ▸ readFormat,
    (operation_exact.mp readOperation) ▸ tagField,
    leftField, datum_exact.mp readLeft,
    rightField, optionalDatum_exact.mp readRight, resultField, datum_exact.mp readResult⟩

/-- Each selected affine calculation operand comes from its exact original field. -/
theorem calculation_operands_source {bits input result}
    (accepted : calculation? bits input = some result) :
    ∃ fields leftInput rightInput resultInput,
      object? ["format", "operation", "left", "right", "result"] input = some fields ∧
      field? fields "left" = some leftInput ∧ ExactDatum bits leftInput result.left ∧
      field? fields "right" = some rightInput ∧ ExactOptionalDatum bits rightInput result.right ∧
      field? fields "result" = some resultInput ∧ ExactDatum bits resultInput result.result := by
  obtain ⟨fields, leftInput, rightInput, resultInput, readFields, _, _, operands⟩ :=
    calculation_original_source accepted
  exact ⟨fields, leftInput, rightInput, resultInput, readFields, operands⟩

/-- An admitted original calculation and successful check give the real mathematical result. -/
theorem calculation_original_bytes_sound {bits bytes limits result}
    (accepted : decodeBytes (calculation? bits) bytes limits = some result)
    (checked : (MeasureCalculation.check result).isSome = true) :
    (∃ input, Grammar.ByteDocument bytes input ∧ Grammar.Admissible limits bytes input ∧
      ExactCalculation bits input result) ∧ result.denotation := by
  obtain ⟨input, document, admissible, decoded⟩ := decodeBytes_sound accepted
  obtain ⟨certificate, _⟩ := Option.isSome_iff_exists.mp checked
  exact ⟨⟨input, document, admissible, calculation_original_source decoded⟩, certificate.sound⟩

#print axioms integerDimension_exact
#print axioms canonicalDimension_exact
#print axioms canonicalDimension_source_unique
#print axioms canonicalDimension_bytes_exact
#print axioms differenceType_exact
#print axioms pointType_exact
#print axioms measureType_exact
#print axioms affineUnit_exact
#print axioms affineUnitBytes_exact
#print axioms decodedUnit_reference_roundtrip
#print axioms decodedDifference_reference_scale

#print axioms datum_exact
#print axioms datum_reference_source
#print axioms operation_exact
#print axioms operation_unknown
#print axioms calculation_original_source
#print axioms calculation_original_bytes_sound
#print axioms calculation_operands_source
end GeoLean.Scientific.MeasureSource

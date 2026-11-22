import GeoLean.Scientific.Measures
import GeoLean.Scientific.MeasureCalculation
import GeoLean.Wire.Fields
import GeoLean.Scientific.DimensionSource

namespace GeoLean.Scientific.MeasureSource
open GeoLean.Wire GeoLean.Wire.Fields Measures

def dimension? (value : GeoLean.Wire.Value) : Option GeoLean.Dimension := do
  let exponents ← array? (fun value => match value with
    | .integer n => if -127 ≤ n ∧ n ≤ 127 then some n else none
    | _ => none) value
  if exponents.length = 7 then
    some ⟨exponents[0]?.getD 0,exponents[1]?.getD 0,exponents[2]?.getD 0,
      exponents[3]?.getD 0,exponents[4]?.getD 0,exponents[5]?.getD 0,exponents[6]?.getD 0⟩
  else none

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
    field? fields "type" = some originalType ∧ type? originalType = some unit.type ∧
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
          exact ⟨fields, originalType, originalScale, originalOffset, rfl, keys, typeField, checkedType,
            scaleField, DimensionSource.rationalField_exact.mp checkedScale, offsetField, DimensionSource.rationalField_exact.mp checkedOffset, valid⟩
        · contradiction
      · rintro ⟨_, originalType, originalScale, originalOffset, same, _, typeField, checkedType,
              scaleField, scaleText, offsetField, offsetText, valid⟩
        cases same
        cases result
        simp [unit?, object?, keys, typeField, checkedType, scaleField, DimensionSource.rationalField_exact.mpr scaleText,
          offsetField, DimensionSource.rationalField_exact.mpr offsetText, valid]
    · simp [unit?, object?, keys, ExactUnit]
  | _ => simp [unit?, object?, ExactUnit]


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

def calculation? (bits : Nat) (value : GeoLean.Wire.Value) : Option MeasureCalculation.Claim := do
  let f ← object? ["format","operation","left","right","result"] value
  literal? "scicert-measure-calculation/0.1" (← field? f "format")
  let op ← match ← field? f "operation" with
    | .string "add" => some Operator.add
    | .string "sub" => some Operator.sub
    | .string "mul" => some Operator.mul
    | .string "div" => some Operator.div
    | .string "convert" => some Operator.convert
    | _ => none
  let left ← datum? bits (← field? f "left")
  let right ← match ← field? f "right" with
    | .null => some none
    | value => some (some (← datum? bits value))
  let result ← datum? bits (← field? f "result")
  some ⟨op,left,right,result⟩
#print axioms affineUnit_exact
#print axioms decodedUnit_reference_roundtrip
#print axioms decodedDifference_reference_scale

end GeoLean.Scientific.MeasureSource

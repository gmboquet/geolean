import GeoLean.Scientific.Dimensions
import GeoLean.Wire.Fields
import GeoLean.Wire.GrammarCompleteness
import Mathlib.Data.List.Forall2

namespace GeoLean.Scientific.DimensionSource
open GeoLean.Wire GeoLean.Wire.Fields

/-- One common rational-dimension decoder, shared by fields and unit scales. -/
def exponents? (bits : Nat) (value : Value) : Option Dimensions.Exponents := do
  let entries ← array? (rational? (min bits 256)) value
  if entries.length=7 then some (fun i => entries.getD i.val 0) else none

/-- The original wire value is a bounded, well-formed rational text. -/
def RationalField (bits : Nat) (input : Value) (value : ℚ) : Prop :=
  ∃ text, input = .string text ∧ GeoLean.Wire.NumericText.RationalText bits text value

theorem rationalField_exact {bits input value} :
    Fields.rational? bits input = some value ↔ RationalField bits input value := by
  constructor
  · exact Fields.rational_has_text_meaning
  · rintro ⟨text, rfl, spelling⟩
    exact (GeoLean.Wire.NumericText.rational_iff_independent_text _ _ _).mpr spelling

private theorem rational_list_exact (bits : Nat) (inputs : List Value) (values : List ℚ) :
    inputs.mapM (Fields.rational? bits) = some values ↔ List.Forall₂ (RationalField bits) inputs values := by
  induction inputs generalizing values with
  | nil => cases values <;> simp
  | cons input rest ih =>
    cases values with
    | nil => simp [List.mapM_cons, Option.bind_eq_some_iff]
    | cons value tail =>
      simp [List.mapM_cons, Option.bind_eq_some_iff, ← ih, ← rationalField_exact]

private theorem rational_array_exact {bits input values} :
    Fields.array? (Fields.rational? bits) input = some values ↔
      ∃ inputs, input = .array inputs ∧ List.Forall₂ (RationalField bits) inputs values := by
  cases input <;> simp [Fields.array?, rational_list_exact]

/-- The seven original rational texts denote these axes in SI order. -/
def ExactExponents (bits : Nat) (input : Value) (result : Dimensions.Exponents) : Prop :=
  ∃ inputs values, input = .array inputs ∧
    List.Forall₂ (RationalField (min bits 256)) inputs values ∧
    ∃ length : values.length = 7, ∀ axis : Fin 7,
      result axis = values[axis.val]'(by rw [length]; exact axis.isLt)

/-- Decoder acceptance preserves the original order and supplies every SI axis. -/
theorem exponents_exact {bits input result} :
    exponents? bits input = some result ↔ ExactExponents bits input result := by
  constructor
  · intro accepted
    unfold exponents? at accepted
    obtain ⟨values, parsed, checked⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨inputs, rfl, original⟩ := rational_array_exact.mp parsed
    split at checked
    · rename_i length
      cases checked
      refine ⟨inputs, values, rfl, original, length, ?_⟩
      intro axis
      have bound : axis.val < values.length := by rw [length]; exact axis.isLt
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem bound]
    · contradiction
  · rintro ⟨inputs, values, rfl, original, length, axes⟩
    have parsed := rational_array_exact.mpr ⟨inputs, rfl, original⟩
    unfold exponents?
    apply Option.bind_eq_some_iff.mpr
    refine ⟨values, parsed, ?_⟩
    simp only [length, if_true, Option.some.injEq]
    funext axis
    have bound : axis.val < values.length := by rw [length]; exact axis.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem bound]
    exact (axes axis).symm

/-- The original byte document must spell the ordered SI exponents within the input limits. -/
theorem exponentsBytes_exact {bits bytes limits result} :
    Fields.decodeBytes (exponents? bits) bytes limits = some result ↔
      ∃ input, Grammar.ByteDocument bytes input ∧ Grammar.Admissible limits bytes input ∧
        ExactExponents bits input result := by
  constructor
  · intro accepted
    obtain ⟨input, document, admissible, decoded⟩ := Fields.decodeBytes_sound accepted
    exact ⟨input, document, admissible, exponents_exact.mp decoded⟩
  · rintro ⟨input, document, admissible, original⟩
    have parsed := Grammar.decoder_complete _ _ _ document admissible
    simpa [Fields.decodeBytes, parsed] using exponents_exact.mpr original

#print axioms exponents_exact
#print axioms exponentsBytes_exact
end GeoLean.Scientific.DimensionSource

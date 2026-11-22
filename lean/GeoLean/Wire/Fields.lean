import GeoLean.Wire.ResourceSoundness
import GeoLean.Wire.RationalText
import Mathlib.Data.List.Perm.Basic

namespace GeoLean.Wire.Fields
open GeoLean.Wire

def object? (keys : List String) : Value → Option (List (String × Value))
  | .object fields => if List.Perm (fields.map Prod.fst) keys then some fields else none
  | _ => none

def field? (fields : List (String × Value)) (name : String) : Option Value := fields.lookup name

def literal? (expected : String) : Value → Option Unit
  | .string actual => if actual = expected then some () else none
  | _ => none

def natural? (maximum : Nat) : Value → Option Nat
  | .integer n => if 0 ≤ n ∧ n ≤ maximum then some n.toNat else none
  | _ => none

/-- A decoded natural integer retains its exact original value and supplied maximum. -/
theorem natural_exact {maximum input result} :
    natural? maximum input = some result ↔ input = .integer (Int.ofNat result) ∧ result ≤ maximum := by
  cases input with
  | integer n =>
    cases n with
    | ofNat n =>
      simp [natural?, and_comm]
      intro same
      subst result
      rfl
    | negSucc n => simp [natural?]
  | _ => simp [natural?]

def rational? (bits : Nat) : Value → Option ℚ
  | .string text => NumericText.rational? bits text
  | _ => none

def array? {α : Type} (decode : Value → Option α) : Value → Option (List α)
  | .array entries => entries.mapM decode
  | _ => none

/-- Exact admission of each original value gives exact admission of the ordered list. -/
theorem mapM_exact_encoding {α β : Type} {decode : β → Option α} {encode : α → β}
    {valid : α → Prop}
    (item : ∀ {input result}, decode input = some result ↔ input = encode result ∧ valid result)
    (inputs : List β) (outputs : List α) :
    inputs.mapM decode = some outputs ↔ inputs = outputs.map encode ∧ ∀ result ∈ outputs, valid result := by
  induction inputs generalizing outputs with
  | nil => cases outputs <;> simp
  | cons head tail ih =>
    cases outputs with
    | nil => simp [List.mapM_cons, Option.bind_eq_some_iff]
    | cons result rest =>
      simp [List.mapM_cons, Option.bind_eq_some_iff, item, ih, and_assoc, and_left_comm, and_comm]

theorem rational_has_text_meaning {bits value q} (accepted : rational? bits value = some q) :
    ∃ text, value = .string text ∧ NumericText.RationalText bits text q := by
  cases value <;> simp only [rational?] at accepted
  all_goals try contradiction
  exact ⟨_, rfl, (NumericText.rational_iff_independent_text _ _ _).mp accepted⟩

def decodeBytes {α : Type} (decode : Value → Option α) (bytes : List UInt8)
    (limits : Limits) : Option α := do
  match parseBytes bytes limits with
  | .error _ => none
  | .ok value => decode value

theorem decodeBytes_sound {α : Type} {decode : Value → Option α}
    {bytes limits result} (accepted : decodeBytes decode bytes limits = some result) :
    ∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
      decode value = some result := by
  unfold decodeBytes at accepted
  cases parsing : parseBytes bytes limits with
  | error error => simp [parsing] at accepted
  | ok value =>
    simp only [parsing] at accepted
    exact ⟨value, (Grammar.decoder_sound _ _ _ parsing).1,
      (Grammar.decoder_sound _ _ _ parsing).2, accepted⟩

#print axioms natural_exact
#print axioms mapM_exact_encoding
#print axioms rational_has_text_meaning
#print axioms decodeBytes_sound
end GeoLean.Wire.Fields

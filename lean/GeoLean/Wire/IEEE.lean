import GeoLean.General.IEEEResidual

/-! Exact finite IEEE array values and directed enclosures. The magnitude
decoder and rounding computation are shared with the residual profile. -/
namespace GeoLean.Wire.IEEE

open GeoLean.General.IEEEResidual

structure FiniteValue where
  negative : Bool
  magnitude : ℚ
  deriving DecidableEq, Repr

def FiniteValue.rational (value : FiniteValue) : ℚ :=
  if value.negative then -value.magnitude else value.magnitude

/-- Preserve the sign bit even when the rational value is zero. Both signed
nonfinite encodings and integers outside the format width are rejected. -/
def decode (format : Format) (bits : Nat) : Option FiniteValue :=
  if bits < format.signBit + format.signBit then
    let negative := decide (format.signBit ≤ bits)
    let magnitudeBits := if negative then bits - format.signBit else bits
    (decodeFinite format magnitudeBits).map (FiniteValue.mk negative)
  else none

/-- Exact acceptance and reconstruction of the sign and magnitude of a wire word. -/
theorem decode_exact {format : Format} {bits : Nat} {value : FiniteValue} :
    decode format bits = some value ↔
      bits < format.signBit + format.signBit ∧
      value.negative = decide (format.signBit ≤ bits) ∧
      decodeFinite format (if value.negative then bits - format.signBit else bits) = some value.magnitude := by
  constructor
  · intro accepted
    unfold decode at accepted
    split at accepted
    · rename_i width
      obtain ⟨magnitude, decoded, rfl⟩ := Option.map_eq_some_iff.mp accepted
      exact ⟨width, rfl, decoded⟩
    · contradiction
  · rintro ⟨width, sign, magnitude⟩
    unfold decode
    rw [if_pos width, ← sign]
    exact Option.map_eq_some_iff.mpr ⟨value.magnitude, magnitude, by cases value; rfl⟩

/-- An accepted word is exactly its sign contribution plus a width-bounded
magnitude word. The stored sign is independent of whether the magnitude is zero. -/
theorem decode_sign_magnitude {format : Format} {bits : Nat} {value : FiniteValue} :
    decode format bits = some value ↔
      ∃ magnitudeBits : Nat, magnitudeBits < format.signBit ∧
        bits = (if value.negative then format.signBit else 0) + magnitudeBits ∧
        decodeFinite format magnitudeBits = some value.magnitude := by
  constructor
  · intro accepted
    obtain ⟨width, sign, magnitude⟩ := decode_exact.mp accepted
    cases negative : value.negative
    · have low : bits < format.signBit := by
        by_contra! high
        simp [negative, high] at sign
      exact ⟨bits, low, by simp [negative], by simpa [negative] using magnitude⟩
    · have high : format.signBit ≤ bits := by
        by_contra! low
        simp [negative, Nat.not_le.mpr low] at sign
      refine ⟨bits - format.signBit, by omega, ?_, by simpa [negative] using magnitude⟩
      simp only [negative, if_true]
      omega
  · rintro ⟨magnitudeBits, within, rfl, magnitude⟩
    apply decode_exact.mpr
    cases negative : value.negative
    · exact ⟨by simp [negative]; omega, by simp [negative, Nat.not_le.mpr within],
        by simpa [negative] using magnitude⟩
    · have high : format.signBit ≤ format.signBit + magnitudeBits := by omega
      have strip : format.signBit + magnitudeBits - format.signBit = magnitudeBits := by omega
      exact ⟨by simp [negative]; omega, by simp [negative, high], by simpa [negative, strip] using magnitude⟩

theorem decode_sign {format : Format} {bits : Nat} {value : FiniteValue}
    (accepted : decode format bits = some value) :
    value.negative = decide (format.signBit ≤ bits) := by
  unfold decode at accepted
  split at accepted
  · obtain ⟨magnitude, _, rfl⟩ := Option.map_eq_some_iff.mp accepted
    rfl
  · contradiction

theorem decode_in_width {format : Format} {bits : Nat} {value : FiniteValue}
    (accepted : decode format bits = some value) : bits < format.signBit + format.signBit := by
  unfold decode at accepted
  split at accepted
  · assumption
  · contradiction

/-- Reflection reverses the direction of rounding. Retain the sign when
rounding a strictly negative rational to zero. -/
def directedBits (format : Format) (up : Bool) (value : ℚ) : Option Nat :=
  if value < 0 then (round (-value) (!up) format).map (format.signBit + ·)
  else round value up format

structure CheckedEnclosure (value : ℚ) (bounds : Enclosure) where
  lower : FiniteValue
  upper : FiniteValue
  lowerDecoded : decode bounds.format bounds.lower = some lower
  upperDecoded : decode bounds.format bounds.upper = some upper
  lowerRounded : directedBits bounds.format false value = some bounds.lower
  upperRounded : directedBits bounds.format true value = some bounds.upper
  containment : lower.rational ≤ value ∧ value ≤ upper.rational

/-- Check both exact directed bit patterns and rational containment. -/
def checkEnclosure (value : ℚ) (bounds : Enclosure) : Option (CheckedEnclosure value bounds) :=
  match lowerDecoded : decode bounds.format bounds.lower with
  | none => none
  | some lower =>
    match upperDecoded : decode bounds.format bounds.upper with
    | none => none
    | some upper =>
      if valid : directedBits bounds.format false value = some bounds.lower ∧
          directedBits bounds.format true value = some bounds.upper ∧
          lower.rational ≤ value ∧ value ≤ upper.rational then
        some ⟨lower, upper, lowerDecoded, upperDecoded, valid.1, valid.2.1, valid.2.2⟩
      else none

/-- Enclosure admission requires the exact directed words, finite decoding,
    and containment by their signed rational values. -/
theorem checkEnclosure_exact {value : ℚ} {bounds : Enclosure} :
    (checkEnclosure value bounds).isSome = true ↔
      ∃ lower upper,
        decode bounds.format bounds.lower = some lower ∧
        decode bounds.format bounds.upper = some upper ∧
        directedBits bounds.format false value = some bounds.lower ∧
        directedBits bounds.format true value = some bounds.upper ∧
        lower.rational ≤ value ∧ value ≤ upper.rational := by
  constructor
  · intro accepted
    let checked := (checkEnclosure value bounds).get accepted
    exact ⟨checked.lower, checked.upper, checked.lowerDecoded, checked.upperDecoded,
      checked.lowerRounded, checked.upperRounded, checked.containment⟩
  · rintro ⟨lower, upper, lowerDecoded, upperDecoded, lowerRounded, upperRounded, containment⟩
    have valid : directedBits bounds.format false value = some bounds.lower ∧
        directedBits bounds.format true value = some bounds.upper ∧
        lower.rational ≤ value ∧ value ≤ upper.rational := ⟨lowerRounded, upperRounded, containment⟩
    unfold checkEnclosure
    split
    · rename_i absent
      simp [lowerDecoded] at absent
    · rename_i actualLower foundLower
      have sameLower := Option.some.inj (foundLower.symm.trans lowerDecoded)
      subst actualLower
      split
      · rename_i absent
        simp [upperDecoded] at absent
      · rename_i actualUpper foundUpper
        have sameUpper := Option.some.inj (foundUpper.symm.trans upperDecoded)
        subst actualUpper
        split
        · rfl
        · contradiction

theorem checkEnclosure_sound {value : ℚ} {bounds : Enclosure}
    (accepted : (checkEnclosure value bounds).isSome) :
    ∃ lower upper,
      decode bounds.format bounds.lower = some lower ∧
      decode bounds.format bounds.upper = some upper ∧
      lower.rational ≤ value ∧ value ≤ upper.rational := by
  let checked := (checkEnclosure value bounds).get accepted
  exact ⟨checked.lower, checked.upper, checked.lowerDecoded, checked.upperDecoded, checked.containment⟩

#print axioms decode_exact
#print axioms decode_sign_magnitude
#print axioms checkEnclosure_exact

end GeoLean.Wire.IEEE

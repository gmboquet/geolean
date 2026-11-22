import GeoLean.Wire.IEEE

namespace GeoLean.SignedIEEEFixture

open GeoLean.General.IEEEResidual GeoLean.Wire.IEEE

set_option maxRecDepth 4096

private def vectors : List (Format × Nat × Bool × ℚ) :=
  [ (binary32, 0x00000000, false, 0),
    (binary32, 0x00000001, false, 1 / 2^149),
    (binary32, 0x80000000, true, 0),
    (binary32, 0x80000001, true, -1 / 2^149),
    (binary32, 0x7f7fffff, false, (2^24 - 1) * 2^104),
    (binary64, 0x0000000000000000, false, 0),
    (binary64, 0x8000000000000000, true, 0),
    (binary64, 0x0000000000000001, false, 1 / 2^1074),
    (binary64, 0x8000000000000001, true, -1 / 2^1074),
    (binary64, 0x000fffffffffffff, false, (2^52 - 1) / 2^1074),
    (binary64, 0x0010000000000000, false, 1 / 2^1022),
    (binary64, 0x7fefffffffffffff, false, (2^53 - 1) * 2^971),
    (binary64, 0xffefffffffffffff, true, -(2^53 - 1) * 2^971) ]

theorem signed_words_exact : (vectors.map fun (format, bits, _, _) =>
    (decode format bits).map fun decoded => (decoded.negative, decoded.rational)) =
    (vectors.map fun (_, _, negative, expected) => some (negative, expected)) := by
  decide +kernel

private def third : Enclosure := ⟨binary64, 0x3fd5555555555555, 0x3fd5555555555556⟩
private def tinyNegative : ℚ := -1 / 2^1075
private def negativeUnderflow : Enclosure := ⟨binary64, 0x8000000000000001, 0x8000000000000000⟩

theorem directed_third_enclosure : (checkEnclosure (1/3) third).isSome = true := by decide +kernel
theorem negative_underflow_enclosure : (checkEnclosure tinyNegative negativeUnderflow).isSome = true := by decide +kernel
theorem wrong_zero_sign_refused : (checkEnclosure tinyNegative {negativeUnderflow with upper := 0}).isNone = true := by
  decide +kernel
theorem binary64_infinity_refused : (decode binary64 0x7ff0000000000000).isNone = true := by decide +kernel
theorem binary64_nan_refused : (decode binary64 0xfff8000000000000).isNone = true := by decide +kernel
theorem binary64_excess_width_refused : (decode binary64 (2^64)).isNone = true := by decide +kernel
theorem binary64_upward_overflow_refused :
    (directedBits binary64 true ((2^53 - 1) * 2^971 + 1)).isNone = true := by decide +kernel
theorem binary32_nonfinite_and_excess_width_refused :
    (decode binary32 0x7f800000).isNone = true ∧
    (decode binary32 0xffc00000).isNone = true ∧
    (decode binary32 (2^32)).isNone = true := by decide +kernel

#print axioms signed_words_exact
#print axioms directed_third_enclosure
#print axioms negative_underflow_enclosure
#print axioms wrong_zero_sign_refused
#print axioms binary64_infinity_refused
#print axioms binary64_nan_refused
#print axioms binary64_excess_width_refused
#print axioms binary64_upward_overflow_refused
#print axioms binary32_nonfinite_and_excess_width_refused

end GeoLean.SignedIEEEFixture

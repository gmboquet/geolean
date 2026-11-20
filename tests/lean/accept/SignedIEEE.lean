import GeoLean.Wire.IEEE

open GeoLean.General.IEEEResidual GeoLean.Wire.IEEE

set_option maxRecDepth 4096

private def vectors : List (Format × Nat × Bool × ℚ) :=
  [ (binary32, 0x00000001, false, 1 / 2^149),
    (binary32, 0x80000000, true, 0),
    (binary32, 0x7f7fffff, false, (2^24 - 1) * 2^104),
    (binary64, 0x0000000000000000, false, 0),
    (binary64, 0x8000000000000000, true, 0),
    (binary64, 0x0000000000000001, false, 1 / 2^1074),
    (binary64, 0x8000000000000001, true, -1 / 2^1074),
    (binary64, 0x000fffffffffffff, false, (2^52 - 1) / 2^1074),
    (binary64, 0x0010000000000000, false, 1 / 2^1022),
    (binary64, 0x7fefffffffffffff, false, (2^53 - 1) * 2^971),
    (binary64, 0xffefffffffffffff, true, -(2^53 - 1) * 2^971) ]

example : (vectors.map fun (format, bits, _, _) =>
    (decode format bits).map fun decoded => (decoded.negative, decoded.rational)) =
    (vectors.map fun (_, _, negative, expected) => some (negative, expected)) := by
  decide +kernel

private def third : Enclosure := ⟨binary64, 0x3fd5555555555555, 0x3fd5555555555556⟩
private def tinyNegative : ℚ := -1 / 2^1075
private def negativeUnderflow : Enclosure := ⟨binary64, 0x8000000000000001, 0x8000000000000000⟩

example : (checkEnclosure (1/3) third).isSome = true := by decide +kernel
example : (checkEnclosure tinyNegative negativeUnderflow).isSome = true := by decide +kernel
example : (checkEnclosure tinyNegative {negativeUnderflow with upper := 0}).isNone = true := by
  decide +kernel
example : (decode binary64 0x7ff0000000000000).isNone = true := by decide +kernel
example : (decode binary64 0xfff8000000000000).isNone = true := by decide +kernel
example : (decode binary64 (2^64)).isNone = true := by decide +kernel
example : (directedBits binary64 true ((2^53 - 1) * 2^971 + 1)).isNone = true := by decide +kernel

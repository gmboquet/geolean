import Mathlib.Data.Rat.Cast.Defs
import GeoLean.Wire.StrictJson

/-! Exact conversion of a bounded decimal token. The decoder consumes the
whole string and preserves the original limits on digits and decimal scale. -/
namespace GeoLean.Wire.DecimalText

open GeoLean.Wire (digit)

private structure Digits where
  magnitude : Nat
  count : Nat
  rest : List Char

private def digits? (remaining : Nat) (input : List Char) : Option Digits := do
  let digits := (input.take (remaining + 1)).takeWhile digit
  let count := digits.length
  guard (0 < count ∧ count ≤ remaining)
  let magnitude := digits.foldl (fun total c => total * 10 + (c.toNat - '0'.toNat)) 0
  return ⟨magnitude, count, input.drop count⟩

private def fraction? (remaining : Nat) : List Char → Option (Digits × Nat)
  | '.' :: input => do
    let fraction ← digits? (remaining - 1) input
    return (fraction, remaining - 1 - fraction.count)
  | input => some (⟨0, 0, input⟩, remaining)

private def signedExponent? (remaining : Nat) (input : List Char) : Option (Int × List Char) := do
  let (body, available, negative) := match input with
    | '+' :: rest => (rest, remaining - 1, false)
    | '-' :: rest => (rest, remaining - 1, true)
    | _ => (input, remaining, false)
  let exponent ← digits? available body
  let magnitude := Int.ofNat exponent.magnitude
  return (if negative then -magnitude else magnitude, exponent.rest)

private def exponent? (remaining : Nat) : List Char → Option (Int × List Char)
  | 'e' :: input | 'E' :: input => signedExponent? (remaining - 1) input
  | input => some (0, input)

private def number? (maximum : Nat) (input : List Char) : Option (Rat × List Char) := do
  let (body, remaining, negative) := match input with
    | '-' :: rest => (rest, maximum - 1, true)
    | _ => (input, maximum, false)
  let whole ← digits? remaining body
  guard (whole.count = 1 ∨ body.head? ≠ some '0')
  let (fraction, available) ← fraction? (remaining - whole.count) whole.rest
  let (explicitExponent, rest) ← exponent? available fraction.rest
  let power := explicitExponent - Int.ofNat fraction.count
  guard (power.natAbs ≤ 128)
  let magnitude := Int.ofNat (whole.magnitude * 10 ^ fraction.count + fraction.magnitude)
  let coefficient := if negative then -magnitude else magnitude
  let scale : Nat := 10 ^ power.natAbs
  let value := if power < 0 then mkRat coefficient scale else mkRat (coefficient * Int.ofNat scale) 1
  return (value, rest)

/-- Read a decimal token without JSON coercion or floating-point conversion.
Scientific notation can add a decimal point and an explicit exponent sign. -/
def decimalText? (text : String) : Option Rat := do
  let (value, rest) ← number? 72 text.toList
  guard rest.isEmpty
  return value

end GeoLean.Wire.DecimalText

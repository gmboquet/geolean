import Mathlib.Data.Rat.Cast.Defs
import GeoLean.Wire.StrictJson

/-! Bounded original JSON for the OneStrata response and metadata.

JSON numbers become exact rationals in this profile. Quoted strings remain
strings. String decoding and whitespace use the strict wire primitives.
-/
namespace GeoLean.Proof.OneStrataDecimal

open GeoLean.Wire (Limits consumeWord digit stringLoop ws)

inductive Value where
  | null
  | bool (value : Bool)
  | number (value : Rat)
  | string (value : String)
  | array (values : List Value)
  | object (fields : List (String × Value))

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

/-- A producer summary prints the original bounded decimal as a string.
Scientific notation can add a decimal point and an explicit exponent sign. -/
def decimalText? (text : String) : Option Rat := do
  let (value, rest) ← number? 72 text.toList
  guard rest.isEmpty
  return value

private structure Parsed where
  value : Value
  rest : List Char
  nodesLeft : Nat

mutual
  private def parseValue (limits : Limits) : Nat → Nat → Nat → List Char → Option Parsed
    | 0, _, _, _ => none
    | fuel + 1, depth, nodes, input => do
      guard (depth ≤ limits.depth ∧ 0 < nodes)
      let input := ws input
      let remaining := nodes - 1
      match input with
      | '"' :: rest => do
        let (value, tail) ← (stringLoop limits.stringChars (fuel + 1) rest [] 0).toOption
        return ⟨.string value, tail, remaining⟩
      | '[' :: rest => do
        guard (depth < limits.depth)
        match ws rest with
        | ']' :: tail => some ⟨.array [], tail, remaining⟩
        | tail => parseArray limits fuel (depth + 1) remaining tail []
      | '{' :: rest => do
        guard (depth < limits.depth)
        match ws rest with
        | '}' :: tail => some ⟨.object [], tail, remaining⟩
        | tail => parseObject limits fuel (depth + 1) remaining tail []
      | 't' :: rest => do
        let tail ← consumeWord ['r', 'u', 'e'] rest
        return ⟨.bool true, tail, remaining⟩
      | 'f' :: rest => do
        let tail ← consumeWord ['a', 'l', 's', 'e'] rest
        return ⟨.bool false, tail, remaining⟩
      | 'n' :: rest => do
        let tail ← consumeWord ['u', 'l', 'l'] rest
        return ⟨.null, tail, remaining⟩
      | c :: _ => do
        guard (digit c || c == '-')
        let (value, tail) ← number? 64 input
        return ⟨.number value, tail, remaining⟩
      | [] => none
  termination_by structural fuel _ _ _ => fuel

  private def parseArray (limits : Limits) : Nat → Nat → Nat → List Char → List Value → Option Parsed
    | 0, _, _, _, _ => none
    | fuel + 1, depth, nodes, input, entries => do
      let next ← parseValue limits fuel depth nodes input
      let entries := next.value :: entries
      match ws next.rest with
      | ']' :: tail => some ⟨.array entries.reverse, tail, next.nodesLeft⟩
      | ',' :: tail => parseArray limits fuel depth next.nodesLeft tail entries
      | _ => none
  termination_by structural fuel _ _ _ _ => fuel

  private def parseObject (limits : Limits) :
      Nat → Nat → Nat → List Char → List (String × Value) → Option Parsed
    | 0, _, _, _, _ => none
    | fuel + 1, depth, nodes, input, entries => do
      guard (depth ≤ limits.depth ∧ 0 < nodes)
      let '"' :: rest := ws input | none
      let (key, tail) ← (stringLoop limits.stringChars (fuel + 1) rest [] 0).toOption
      guard (!(entries.any (fun entry => entry.1 == key)))
      let ':' :: valueInput := ws tail | none
      let next ← parseValue limits fuel depth (nodes - 1) valueInput
      let entries := (key, next.value) :: entries
      match ws next.rest with
      | '}' :: tail => some ⟨.object entries.reverse, tail, next.nodesLeft⟩
      | ',' :: tail => parseObject limits fuel depth next.nodesLeft tail entries
      | _ => none
  termination_by structural fuel _ _ _ _ => fuel
end

/-- Decode the complete ASCII original within the caller's wire limits and the
OneStrata response size bound. -/
def decodeBytes (bytes : List UInt8) (limits : GeoLean.Wire.Limits) : Option Value := do
  let size := bytes.length
  guard (size ≤ min limits.bytes 4194304 ∧ 0 < limits.depth ∧ 0 < limits.nodes ∧ 0 < limits.stringChars)
  guard (bytes.all (fun byte => byte.toNat ≤ 127))
  let chars := bytes.map (fun byte => Char.ofNat byte.toNat)
  let result ← parseValue limits (2 * size + 4) 0 limits.nodes chars
  guard ((ws result.rest).isEmpty)
  return result.value

#print axioms decodeBytes

end GeoLean.Proof.OneStrataDecimal

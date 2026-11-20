import GeoLean.Wire.Fields

/-! Exact finite IEEE directed rounding for nonnegative solver residual bounds.
The wire decoder accepts only canonical lowercase, fixed-width bit strings.  All
arithmetic uses naturals, integers and rationals; no host floating point or
native evaluation participates in the kernel check. -/
namespace GeoLean.General.IEEEResidual
open GeoLean.Wire GeoLean.Wire.Fields

structure Format where
  precision : Nat
  exponentBits : Nat
  fractionBits : Nat
  bias : Nat
  emin : Int
  emax : Int
  hexDigits : Nat
  deriving DecidableEq

def binary32 : Format := ⟨24, 8, 23, 127, -126, 127, 8⟩
def binary64 : Format := ⟨53, 11, 52, 1023, -1022, 1023, 16⟩

def Format.subnormalExponent (f : Format) : Int :=
  f.emin - (f.precision - 1 : Nat)

def Format.signBit (f : Format) : Nat := 2^(f.exponentBits+f.fractionBits)
def Format.exponentScale (f : Format) : Nat := 2^f.fractionBits
def Format.exponentMask (f : Format) : Nat := 2^f.exponentBits-1
def Format.infinityBits (f : Format) : Nat := f.exponentMask*f.exponentScale
def Format.maxFiniteBits (f : Format) : Nat :=
  (f.exponentMask-1)*f.exponentScale+(f.exponentScale-1)

/-- An exact rational power of two for a signed integer exponent. -/
def pow2 (exponent : Int) : ℚ :=
  if 0 ≤ exponent then (2:ℚ)^exponent.toNat else 1/(2:ℚ)^(-exponent).toNat

def scaledInteger (significand : Nat) (exponent : Int) : ℚ :=
  (significand:ℚ)*pow2 exponent

/-- Decode a finite, nonnegative IEEE value.  Negative zero is deliberately not
identified with canonical rational zero in this residual-bound profile. -/
def decodeFinite (f : Format) (bits : Nat) : Option ℚ :=
  if f.signBit ≤ bits then none else
    let exponent := (bits/f.exponentScale)%(2^f.exponentBits)
    let fraction := bits%f.exponentScale
    if exponent = f.exponentMask then none else
      if exponent = 0 then
        some (scaledInteger fraction f.subnormalExponent)
      else
        some (scaledInteger (2^(f.precision-1)+fraction)
          ((exponent:Int)-f.bias-(f.precision-1:Nat)))

def maximum (f : Format) : ℚ :=
  scaledInteger (2^f.precision-1) (f.emax-(f.precision-1:Nat))

/-- The initial bit-length estimate differs from floor(log2(q)) by at most one;
the two comparisons select the exact binade without an unbounded search. -/
def floorExponent (q : ℚ) : Int :=
  let estimate := (Nat.log2 q.num.natAbs:Int)-(Nat.log2 q.den:Int)
  if q < pow2 estimate then estimate-1
  else if pow2 (estimate+1) ≤ q then estimate+1
  else estimate

/-- Round a nonnegative rational in one direction.  `none` denotes upward
overflow to infinity, which the finite residual-enclosure profile rejects. -/
def round (q : ℚ) (up : Bool) (f : Format) : Option Nat :=
  if q < 0 then none else if q = 0 then some 0 else
    if maximum f < q then
      if up then none else some f.maxFiniteBits
    else
      let exponent := floorExponent q
      let quantumExponent := if exponent < f.emin then f.subnormalExponent
        else exponent-(f.precision-1:Nat)
      let scaled := q/pow2 quantumExponent
      let floor := scaled.floor.toNat
      let rounded := if up ∧ scaled ≠ (floor:ℚ) then floor+1 else floor
      let carried := rounded = 2^f.precision
      let significand := if carried then rounded/2 else rounded
      let resultExponent := if carried then exponent+1 else exponent
      if significand = 0 then some 0 else
        let bits := if 2^(f.precision-1) ≤ significand then
          let normalExponent := max resultExponent f.emin
          let exponentField := (normalExponent+f.bias).toNat
          exponentField*f.exponentScale+(significand-2^(f.precision-1))
        else significand
        if f.infinityBits ≤ bits then none else some bits

structure Enclosure where
  format : Format
  lower : Nat
  upper : Nat
  deriving DecidableEq

/-- Native recomputation of both directed rounding identities, not merely an
interval-containment test. -/
def Enclosure.Valid (enclosure : Enclosure) (q : ℚ) : Prop :=
  0 ≤ q ∧ round q false enclosure.format = some enclosure.lower ∧
    round q true enclosure.format = some enclosure.upper

instance (enclosure : Enclosure) (q : ℚ) : Decidable (enclosure.Valid q) := by
  unfold Enclosure.Valid; infer_instance

def decodeFormat : Value → Option Format
  | .string "binary32" => some binary32
  | .string "binary64" => some binary64
  | _ => none

def lowerHex? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat-'0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat-'a'.toNat+10)
  else none

def hexValue? (characters : List Char) : Option Nat := do
  let digits ← characters.mapM lowerHex?
  some (digits.foldl (fun value digit => value*16+digit) 0)

def decodeBits (width : Nat) : Value → Option Nat
  | .string text =>
    match text.toList with
    | '0'::'x'::digits => if digits.length = width then hexValue? digits else none
    | _ => none
  | _ => none

def decodeEnclosure : Value → Option Enclosure := fun value => do
  let fields ← object? ["format", "lower", "upper"] value
  let format ← decodeFormat (← field? fields "format")
  let lower ← decodeBits format.hexDigits (← field? fields "lower")
  let upper ← decodeBits format.hexDigits (← field? fields "upper")
  some ⟨format, lower, upper⟩

end GeoLean.General.IEEEResidual

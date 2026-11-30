import GeoLean.Wire.IEEE

/-! Check represented pre-window fusion from exact little-endian tensor words.
Logarithm, row normalization and exponentiation are separate obligations. -/
namespace GeoLean.OneStrata.R01.OriginalFusionWords
open GeoLean.General.IEEEResidual GeoLean.Wire.IEEE

inductive DType where
  | float16 | bfloat16 | float32 | float64
  deriving DecidableEq

def DType.format : DType → Format
  | .float16 => ⟨11, 5, 10, 15, -14, 15, 4⟩
  | .bfloat16 => ⟨8, 8, 7, 127, -126, 127, 4⟩
  | .float32 => binary32
  | .float64 => binary64

def DType.byteWidth : DType → Nat
  | .float16 | .bfloat16 => 2
  | .float32 => 4
  | .float64 => 8

private def DType.multiplyType (dtype : DType) : DType :=
  if dtype = .float16 ∨ dtype = .bfloat16 then .float32 else dtype

/-- The original records contain little-endian words and no implicit padding. -/
def littleEndian (bytes : List UInt8) : Nat :=
  bytes.foldr (fun byte high => byte.toNat + 256 * high) 0

def words (dtype : DType) (count : Nat) (bytes : List UInt8) : Option (List Nat) := do
  let width := dtype.byteWidth
  guard (bytes.length = count * width)
  let rec unpack (remaining : Nat) (rest : List UInt8) (result : List Nat) : List Nat :=
    match remaining with
    | 0 => result.reverse
    | n + 1 => unpack n (rest.drop width) (littleEndian (rest.take width) :: result)
  return unpack count bytes []

private def unsignedNearest (format : Format) (value : ℚ) : Option Nat := do
  if maximum format < value then
    let halfUlp := pow2 (format.emax - (format.precision : Int))
    if value < maximum format + halfUlp then return format.maxFiniteBits else none
  else
    let lower ← round value false format
    let upper ← round value true format
    let lowValue ← decodeFinite format lower
    let highValue ← decodeFinite format upper
    let below := value - lowValue
    let above := highValue - value
    if below < above ∨ (below = above ∧ lower % 2 = 0) then return lower else return upper

/-- Finite round-to-nearest-even using the exact adjacent represented values. -/
def nearest (dtype : DType) (value : ℚ) (negativeZero : Bool := false) : Option Nat := do
  let negative := value < 0 ∨ (value = 0 ∧ negativeZero)
  let f := dtype.format
  let word ← unsignedNearest f (if negative then -value else value)
  return (if negative then f.signBit else 0) + word

private def negativeInfinity (dtype : DType) : Nat :=
  dtype.format.signBit + dtype.format.infinityBits

private def floorThreshold : ℚ := 4951760157141521 / 4951760157141521099596496896

structure Formats where
  global : DType
  localType : DType
  output : DType

structure Tensors where
  globalProbability : List UInt8
  globalFloor : List UInt8
  globalLog : List UInt8
  localLogits : List UInt8
  scaledLocal : List UInt8
  fusedLogits : List UInt8
  scale : List UInt8

private def checkCell (types : Formats) (scale workingScale : FiniteValue)
    (globalProbability globalFloor globalLog localLogit scaledLocal fusedLogit : Nat) : Option Unit := do
  let probability ← decode types.global.format globalProbability
  guard (0 ≤ probability.rational ∧ probability.rational ≤ 1)
  let floorWord ← nearest types.global floorThreshold
  let floorValue ← decode types.global.format floorWord
  let clamped := if probability.rational < floorValue.rational then floorWord else globalProbability
  guard (globalFloor = clamped)
  let floored ← decode types.global.format globalFloor
  let contextual ← decode types.localType.format localLogit
  guard (scale.magnitude = 0 → localLogit = 0)
  let productType := types.localType.multiplyType
  let productWord ← nearest productType (contextual.rational * workingScale.rational)
    (contextual.negative != workingScale.negative)
  let product ← decode productType.format productWord
  let expectedScaled ← nearest types.localType product.rational product.negative
  guard (scaledLocal = expectedScaled)
  let scaled ← decode types.localType.format scaledLocal
  if floored.magnitude = 0 then
    guard (globalLog = negativeInfinity types.global ∧ fusedLogit = negativeInfinity types.output)
  else
    let base ← decode types.global.format globalLog
    guard (base.rational ≤ 0)
    let fused ← nearest types.output (base.rational + scaled.rational) (base.negative && scaled.negative)
    guard (fusedLogit = fused)

/-- Reopen every represented floor, contextual product and fused logit word.
The caller binds this finite transcript and the output and grid identities to the observed forward. -/
def replay (types : Formats) (count : Nat) (selectedScale : ℚ) (negativeScaleZero : Bool)
    (tensors : Tensors) : Option Unit := do
  guard (0 < count ∧ count ≤ 300000)
  let [scaleWord] ← words .float64 1 tensors.scale | none
  let expected ← nearest .float64 selectedScale negativeScaleZero
  guard (scaleWord = expected)
  let scale ← decode binary64 scaleWord
  let workingWord ← nearest types.localType.multiplyType scale.rational scale.negative
  let workingScale ← decode types.localType.multiplyType.format workingWord
  let probabilities ← words types.global count tensors.globalProbability
  let floors ← words types.global count tensors.globalFloor
  let logs ← words types.global count tensors.globalLog
  let localWords ← words types.localType count tensors.localLogits
  let scaled ← words types.localType count tensors.scaledLocal
  let fused ← words types.output count tensors.fusedLogits
  let samples := probabilities.zip (floors.zip (logs.zip (localWords.zip (scaled.zip fused))))
  samples.foldlM (fun _ (probability, floor, base, contextual, product, output) =>
    checkCell types scale workingScale probability floor base contextual product output) ()

end GeoLean.OneStrata.R01.OriginalFusionWords

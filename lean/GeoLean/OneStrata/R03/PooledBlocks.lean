import GeoLean.OneStrata.R03.PriorProjection
import GeoLean.Wire.Fields

/-! A OneStrata pooled display partitions whole consecutive depth groups.
Each block retains the fitted age, exact weighted moments and intersection
of its members' bounds. -/
namespace GeoLean.OneStrata.R03.PooledBlocks

open GeoLean.Wire
open PriorProjection (Group)

structure Piece where
  positions : List Nat
  age : ℚ
  moments : Group

structure Block where
  positions : List Nat
  age : ℚ
  weight : ℚ
  weightedTarget : ℚ
  lower : ℚ
  upper : ℚ
  deriving DecidableEq

def position? (value : Value) : Option Nat := do
  let position ← Fields.natural? 4096 value
  guard (0 < position)
  return position

private def number? := Fields.rational? 8192

def block? (value : Value) : Option Block := do
  let fields ← Fields.object? ["positions", "age_bp_years", "weight", "weighted_target_age",
    "active_age_bounds_bp_years"] value
  let .array [lower, upper] ← fields.lookup "active_age_bounds_bp_years" | none
  return ⟨← fields.lookup "positions" >>= Fields.array? position?,
    ← fields.lookup "age_bp_years" >>= number?, ← fields.lookup "weight" >>= number?,
    ← fields.lookup "weighted_target_age" >>= number?, ← number? lower, ← number? upper⟩

/-- The clipped weighted mean is the block's fitted age. Every included
depth group must actually have that same certified age. -/
def describe (pieces : List Piece) : Option Block := do
  let first :: rest := pieces | none
  guard (rest.all fun piece => piece.age == first.age)
  let weight := (pieces.map fun piece => piece.moments.weight).sum
  let target := (pieces.map fun piece => piece.moments.weightedTarget).sum
  let lower := rest.foldl (fun bound piece => max bound piece.moments.lower) first.moments.lower
  let upper := rest.foldl (fun bound piece => min bound piece.moments.upper) first.moments.upper
  guard (0 < weight ∧ lower ≤ upper ∧ first.age = min upper (max lower (target / weight)))
  return ⟨pieces.flatMap Piece.positions, first.age, weight, target, lower, upper⟩

private def split? (count : Nat) (pieces : List Piece) :
    Option { pair : List Piece × List Piece // pair.1 ++ pair.2 = pieces } :=
  match pieces with
  | [] => if count = 0 then some ⟨([], []), rfl⟩ else none
  | piece :: rest =>
    if count = 0 then some ⟨([], piece :: rest), rfl⟩
    else if piece.positions.length ≤ count then do
      let ⟨(front, suffix), consumed⟩ ← split? (count - piece.positions.length) rest
      return ⟨(piece :: front, suffix), congrArg (List.cons piece) consumed⟩
    else none

structure Checked (pieces : List Piece) (published : List Block) where
  partition : List (List Piece)
  covers : partition.flatten = pieces
  displays : partition.mapM describe = some published

def check (pieces : List Piece) (published : List Block) : Option (Checked pieces published) :=
  match published with
  | [] => match pieces with
    | [] => some ⟨[], rfl, rfl⟩
    | _ :: _ => none
  | block :: rest => do
    let ⟨(front, suffix), consumed⟩ ← split? block.positions.length pieces
    let .isTrue exactDisplay := inferInstanceAs (Decidable (describe front = some block)) | none
    let remaining ← check suffix rest
    return ⟨front :: remaining.partition,
      by simpa [remaining.covers] using consumed,
      by simp [List.mapM_cons, exactDisplay, remaining.displays]⟩
  termination_by structural published

end GeoLean.OneStrata.R03.PooledBlocks

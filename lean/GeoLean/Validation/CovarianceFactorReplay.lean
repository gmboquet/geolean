import Mathlib.Data.Rat.Defs

/-! Exact rational candidate factors for the bounded covariance decoder.
The decoder checks the candidate factorization independently. -/
namespace GeoLean.Validation.CovarianceFactorReplay

structure Factors where
  lower : List (List ℚ)
  diagonal : List ℚ
  deriving DecidableEq, Repr

def entry (matrix : List (List ℚ)) (row column : ℕ) : ℚ :=
  ((matrix[row]?).getD [])[column]?.getD 0

def eliminate : ℕ → List (List ℚ) → Option Factors
  | _, [] => some ⟨[], []⟩
  | 0, _ :: _ => none
  | fuel + 1, first :: rows => do
    let pivot ← first.head?
    guard (0 ≤ pivot)
    let below ← rows.mapM List.head?
    if pivot = 0 then
      guard (first.tail.all (fun value => decide (value = 0)) && below.all (fun value => decide (value = 0)))
    let multipliers := below.map fun value => if pivot = 0 then 0 else value / pivot
    let reduced := List.zipWith (fun row factor =>
      List.zipWith (fun value coefficient => value - factor * coefficient) row.tail first.tail) rows multipliers
    let rest ← eliminate fuel reduced
    return ⟨(1 :: List.replicate rows.length 0) :: List.zipWith List.cons multipliers rest.lower,
      pivot :: rest.diagonal⟩

/-- Solve the unit triangular system whose right-hand side is the column
of the first zero pivot. The independent checker verifies the resulting
nonzero direction against the original covariance. -/
def Factors.nullDirection (factors : Factors) : Option (List ℚ) := do
  let pivot ← factors.diagonal.findIdx? fun value => decide (value = 0)
  let reversed := (List.range factors.diagonal.length).reverse
  return reversed.foldl (fun suffix index =>
    let known := (suffix.zipIdx.map fun (value, offset) =>
      entry factors.lower (index + 1 + offset) index * value).sum
    let rhs : ℚ := if index = pivot then 1 else 0
    (rhs - known) :: suffix) []

theorem zero_pivot_with_nonzero_coupling_is_refused {fuel : ℕ} {top : List ℚ} {rows : List (List ℚ)}
    (coupled : top.all (fun value => decide (value = 0)) = false) :
    eliminate (fuel + 1) ((0 :: top) :: rows) = none := by
  simp [eliminate, coupled, guard] <;> intros <;> rfl

#print axioms zero_pivot_with_nonzero_coupling_is_refused

end GeoLean.Validation.CovarianceFactorReplay

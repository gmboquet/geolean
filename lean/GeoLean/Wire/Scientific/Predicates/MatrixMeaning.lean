import GeoLean.Wire.Scientific.Objects.Packets
import GeoLean.MatrixBounds

namespace GeoLean.Scientific.Predicates
open GeoLean.Wire GeoLean.Scientific.Objects
open scoped BigOperators

abbrev rationalOff {n : Nat} := @GeoLean.MatrixBounds.rationalOff n
abbrev rationalRowMargin {n : Nat} := @GeoLean.MatrixBounds.rationalRowMargin n

def realMatrix {entries reference} (m : MatrixView entries reference) :
    Fin m.space.payload.value.dimension.val → Fin m.space.payload.value.dimension.val → ℝ :=
  fun i j => ((matrixDenote m i j : Rat) : ℝ)

structure MatrixStability {entries reference} (m : MatrixView entries reference) where
  lower : Rat
  positive : 0 < lower
  symmetric : ∀ i j,matrixDenote m i j = matrixDenote m j i
  dominant : ∀ i,lower + ∑ j,|rationalOff (matrixDenote m) i j| ≤ matrixDenote m i i

private def certifyAtMargin {entries reference} (m : MatrixView entries reference) {floor : ℚ}
    (computed : GeoLean.MatrixBounds.gershgorinLower (matrixDenote m) = some floor) (lower : ℚ) :
    Option {certificate : MatrixStability m // certificate.lower = lower} := do
  let .isTrue positive := inferInstanceAs (Decidable (0 < lower)) | none
  let .isTrue symmetric := inferInstanceAs (Decidable (∀ i j, matrixDenote m i j = matrixDenote m j i)) | none
  let .isTrue bounded := inferInstanceAs (Decidable (lower ≤ floor)) | none
  let rows := (GeoLean.MatrixBounds.gershgorinLower_spec computed).1
  return ⟨⟨lower, positive, symmetric, fun i => (add_le_add_right bounded _).trans (rows i)⟩, rfl⟩

/-- Check the requested positive lower bound against the recomputed margin
of the source-typed matrix. A conservative requested bound remains valid. -/
def certifyDeclaredMatrix {entries reference} (m : MatrixView entries reference) (lower : ℚ) :
    Option {certificate : MatrixStability m // certificate.lower = lower} := do
  let ⟨_, computed⟩ ← (GeoLean.MatrixBounds.gershgorinLower (matrixDenote m)).attach
  certifyAtMargin m computed lower

def certifyMatrix {entries reference} (m : MatrixView entries reference) : Option (MatrixStability m) := do
  let ⟨lower, computed⟩ ← (GeoLean.MatrixBounds.gershgorinLower (matrixDenote m)).attach
  (certifyAtMargin m computed lower).map Subtype.val

theorem rational_off_cast {n : Nat} (A : Fin n → Fin n → Rat) (i j : Fin n) :
    ((rationalOff A i j : Rat) : ℝ) = GeoLean.MatrixBounds.off (fun i j => ((A i j : Rat) : ℝ)) i j := by
  by_cases h : i = j <;> simp [rationalOff, GeoLean.MatrixBounds.rationalOff, GeoLean.MatrixBounds.off, h]

theorem stability_real_conditions {entries reference} {m : MatrixView entries reference} (cert : MatrixStability m) :
    0 < (cert.lower : ℝ) ∧
    (∀ i j,realMatrix m i j = realMatrix m j i) ∧
    ∀ i,(cert.lower : ℝ)+∑ j,|GeoLean.MatrixBounds.off (realMatrix m) i j| ≤ realMatrix m i i := by
  refine ⟨by exact_mod_cast cert.positive,?_,?_⟩
  · intro i j; exact congrArg (fun q : Rat => (q : ℝ)) (cert.symmetric i j)
  · intro i
    have bound := cert.dominant i
    have realBound : ((cert.lower + ∑ j,|rationalOff (matrixDenote m) i j| : Rat) : ℝ) ≤
        ((matrixDenote m i i : Rat) : ℝ) := by exact_mod_cast bound
    simpa only [Rat.cast_add,Rat.cast_sum,Rat.cast_abs,rational_off_cast,realMatrix] using realBound

theorem matrix_stability_squared {entries reference} {m : MatrixView entries reference} (cert : MatrixStability m)
    (x : Fin m.space.payload.value.dimension.val → ℝ) :
    (cert.lower : ℝ)^2 * GeoLean.MatrixBounds.squareNorm x ≤
      GeoLean.MatrixBounds.squareNorm (GeoLean.MatrixBounds.applyMatrix (realMatrix m) x) := by
  obtain ⟨positive,symmetric,dominant⟩ := stability_real_conditions cert
  exact GeoLean.MatrixBounds.squared_stability _ _ positive symmetric dominant x

theorem matrix_solution_exists_unique {entries reference} {m : MatrixView entries reference} (cert : MatrixStability m)
    (b : Fin m.space.payload.value.dimension.val → ℝ) :
    ∃! u,GeoLean.MatrixBounds.applyMatrix (realMatrix m) u = b := by
  obtain ⟨positive,symmetric,dominant⟩ := stability_real_conditions cert
  exact GeoLean.MatrixBounds.unique_solution _ _ positive symmetric dominant b

#print axioms rational_off_cast
#print axioms stability_real_conditions
#print axioms matrix_stability_squared
#print axioms matrix_solution_exists_unique
end GeoLean.Scientific.Predicates

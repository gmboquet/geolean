import Mathlib

/-!
# Positive real diagonal mass operators on finite complex Euclidean spaces

This module supplies concrete material operators for the abstract real-part and
real-self-pairing premises in `GeoLean.Physics.SimPEGMaxwellEnergy`.  A real
weight function on any finite index type defines a complex-linear diagonal
operator.  Its self-pairing is the real weighted sum of coordinate squared
norms; consequently its imaginary part vanishes for every real weight function,
and its real part is strictly positive away from zero when every weight is
strictly positive.  The operator is also symmetric and self-adjoint.

No mesh, conductivity model, or other problem-specific structure is assumed.
-/

namespace GeoLean.Physics.DiagonalMassPositivity

open scoped InnerProductSpace

variable {ι : Type*} [Fintype ι]

/-- The complex-linear operator multiplying coordinate `i` by the real weight
`weight i`, embedded in `ℂ`. -/
def diagonalMass (weight : ι → ℝ) :
    EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι where
  toFun x := WithLp.toLp 2 (fun i => (weight i : ℂ) * x i)
  map_add' x y := by
    ext i
    simp [mul_add]
  map_smul' c x := by
    ext i
    simp [mul_left_comm]

@[simp]
theorem diagonalMass_apply (weight : ι → ℝ) (x : EuclideanSpace ℂ ι) (i : ι) :
    diagonalMass weight x i = (weight i : ℂ) * x i :=
  rfl

/-- The self-pairing of a real diagonal operator is the complex embedding of a
real weighted sum of coordinate squared norms. -/
theorem selfPairing_diagonalMass (weight : ι → ℝ) (x : EuclideanSpace ℂ ι) :
    ⟪diagonalMass weight x, x⟫_ℂ =
      ((∑ i, weight i * Complex.normSq (x i) : ℝ) : ℂ) := by
  simp only [diagonalMass_apply, PiLp.inner_apply, RCLike.inner_apply,
    map_mul, Complex.conj_ofReal]
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.ofReal_mul]
  calc
    x i * ((weight i : ℂ) * starRingEnd ℂ (x i)) =
        (weight i : ℂ) * (x i * starRingEnd ℂ (x i)) := by ring
    _ = (weight i : ℂ) * (Complex.normSq (x i) : ℂ) := by
      rw [Complex.mul_conj]

/-- The real part of the diagonal self-pairing is its weighted coordinate
squared-norm sum. -/
theorem selfPairing_diagonalMass_re (weight : ι → ℝ) (x : EuclideanSpace ℂ ι) :
    (⟪diagonalMass weight x, x⟫_ℂ).re =
      ∑ i, weight i * Complex.normSq (x i) := by
  rw [selfPairing_diagonalMass]
  exact Complex.ofReal_re _

/-- Every real diagonal operator has real self-pairing.  This discharges the
`edgeDiagonalReal` premise of the SimPEG energy theorems when used as
`edgeMass`, and gives the same reality property for `faceMass`. -/
theorem selfPairing_diagonalMass_im (weight : ι → ℝ) (x : EuclideanSpace ℂ ι) :
    (⟪diagonalMass weight x, x⟫_ℂ).im = 0 := by
  rw [selfPairing_diagonalMass]
  exact Complex.ofReal_im _

/-- Strictly positive real weights give a strictly positive real self-pairing
for every nonzero vector.  This discharges either the `edgePositive` or
`facePositive` premise of the SimPEG energy theorems. -/
theorem selfPairing_diagonalMass_re_pos (weight : ι → ℝ)
    (positiveWeight : ∀ i, 0 < weight i) (x : EuclideanSpace ℂ ι)
    (nonzero : x ≠ 0) :
    0 < (⟪diagonalMass weight x, x⟫_ℂ).re := by
  rw [selfPairing_diagonalMass_re]
  have nonzeroCoordinate : ∃ i, x i ≠ 0 := by
    by_contra noNonzeroCoordinate
    push_neg at noNonzeroCoordinate
    apply nonzero
    ext i
    simpa using noNonzeroCoordinate i
  obtain ⟨i, hi⟩ := nonzeroCoordinate
  apply Finset.sum_pos'
  · intro j _
    exact mul_nonneg (positiveWeight j).le (Complex.normSq_nonneg _)
  · exact ⟨i, Finset.mem_univ i,
      mul_pos (positiveWeight i) (Complex.normSq_pos.mpr hi)⟩

/-- A real diagonal operator is symmetric for the complex inner product. -/
theorem diagonalMass_isSymmetric (weight : ι → ℝ) :
    (diagonalMass weight).IsSymmetric := by
  intro x y
  simp only [diagonalMass_apply, PiLp.inner_apply, RCLike.inner_apply,
    map_mul, Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- On a finite complex Euclidean space, a real diagonal operator equals its
inner-product adjoint. -/
theorem diagonalMass_adjoint (weight : ι → ℝ) :
    (diagonalMass weight).adjoint = diagonalMass weight :=
  (diagonalMass_isSymmetric weight).adjoint_eq

/-- A real diagonal operator is self-adjoint in the finite-dimensional linear
map star algebra. -/
theorem diagonalMass_isSelfAdjoint (weight : ι → ℝ) :
    IsSelfAdjoint (diagonalMass weight) :=
  diagonalMass_adjoint weight

#print axioms diagonalMass
#print axioms diagonalMass_apply
#print axioms selfPairing_diagonalMass
#print axioms selfPairing_diagonalMass_re
#print axioms selfPairing_diagonalMass_im
#print axioms selfPairing_diagonalMass_re_pos
#print axioms diagonalMass_isSymmetric
#print axioms diagonalMass_adjoint
#print axioms diagonalMass_isSelfAdjoint

end GeoLean.Physics.DiagonalMassPositivity

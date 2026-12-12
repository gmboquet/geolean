import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Constrained magnetic-variance algebra

The projector is `P v = v - (e · v)e` for a unit vector `e`, and the
constrained operator is `P M P`.  These are exactly the Appendix-B matrix
conventions.  The results below are finite-dimensional algebra only: they do
not recompute an event normal or assign extremal eigenvectors without an
additional spectral ordering hypothesis.
-/

noncomputable section

namespace GeoLean.Physics.ConstrainedMagneticVariance

open scoped BigOperators

/-- Euclidean dot product on three Cartesian components. -/
def dot (v w : Fin 3 → ℝ) : ℝ := ∑ i, v i * w i

/-- Matrix-vector multiplication for a real `3 × 3` matrix. -/
def matVec (M : Fin 3 → Fin 3 → ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => ∑ j, M i j * v j

/-- Orthogonal projector onto the plane perpendicular to `e`. -/
def project (e v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => v i - dot e v * e i

/-- The projected magnetic-variance operator `P M P`. -/
def constrainedVariance (M : Fin 3 → Fin 3 → ℝ) (e v : Fin 3 → ℝ) :
    Fin 3 → ℝ := project e (matVec M (project e v))

/-- Printed finite-sample covariance convention `Mᵢⱼ = ⟨Bi Bj⟩-⟨Bi⟩⟨Bj⟩`.
Every sample has equal weight and the same finite index set. -/
def magneticCovariance {Index : Type*} [Fintype Index]
    (samples : Index → Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun i j => (𝔼 k, samples k i * samples k j) -
    (𝔼 k, samples k i) * (𝔼 k, samples k j)

/-- Dot-product symmetry. -/
theorem dot_comm (v w : Fin 3 → ℝ) : dot v w = dot w v := by
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Covariance symmetry under the printed uniform finite-sample convention. -/
theorem magneticCovariance_symmetric {Index : Type*} [Fintype Index]
    (samples : Index → Fin 3 → ℝ) (i j : Fin 3) :
    magneticCovariance samples i j = magneticCovariance samples j i := by
  unfold magneticCovariance
  have h : (𝔼 k, samples k i * samples k j) = 𝔼 k, samples k j * samples k i := by
    apply Finset.expect_congr rfl
    intro k _
    ring
  rw [h]
  ring

private theorem project_add (e v w : Fin 3 → ℝ) :
    project e (v + w) = project e v + project e w := by
  have hdot : dot e (v + w) = dot e v + dot e w := by
    simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  funext i
  simp only [project, Pi.add_apply, hdot]
  ring

private theorem project_smul (e : Fin 3 → ℝ) (c : ℝ) (v : Fin 3 → ℝ) :
    project e (c • v) = c • project e v := by
  have hdot : dot e (c • v) = c * dot e v := by
    simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  funext i
  simp only [project, Pi.smul_apply, smul_eq_mul, hdot]
  ring

/-- A unit `e` is in the kernel of its perpendicular projector. -/
theorem project_e (e : Fin 3 → ℝ) (unit : dot e e = 1) : project e e = 0 := by
  funext i
  simp [project, unit]

/-- The projected vector is perpendicular to the constraining unit vector. -/
theorem dot_e_project (e v : Fin 3 → ℝ) (unit : dot e e = 1) :
    dot e (project e v) = 0 := by
  change (∑ i, e i * (v i - dot e v * e i)) = 0
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  have hsum : (∑ i, e i * (dot e v * e i)) = dot e v * dot e e := by
    rw [show dot e e = ∑ i, e i * e i from rfl, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum, unit, mul_one]
  change dot e v - dot e v = 0
  ring

/-- The perpendicular projector is idempotent. -/
theorem project_idempotent (e v : Fin 3 → ℝ) (unit : dot e e = 1) :
    project e (project e v) = project e v := by
  funext i
  simp [project, dot_e_project e v unit]

/-- `e` is always a zero-eigenvalue direction of `P M P`; no generic claim
that `e` is perpendicular to itself is made. -/
theorem constrainedVariance_e_zero (M : Fin 3 → Fin 3 → ℝ) (e : Fin 3 → ℝ)
    (unit : dot e e = 1) : constrainedVariance M e e = 0 := by
  unfold constrainedVariance
  rw [project_e e unit]
  have hzero : matVec M 0 = 0 := by
    funext i
    simp [matVec]
  rw [hzero]
  funext i
  simp [project, dot]

/-- An `M`-eigenvector already in the perpendicular plane remains an
eigenvector of `P M P` with the same eigenvalue. -/
theorem constrainedVariance_eigen_of_perpendicular
    (M : Fin 3 → Fin 3 → ℝ) (e n : Fin 3 → ℝ) (lambda : ℝ)
    (perpendicular : project e n = n)
    (eigenvector : matVec M n = lambda • n) :
    constrainedVariance M e n = lambda • n := by
  unfold constrainedVariance
  rw [perpendicular, eigenvector, project_smul, perpendicular]

/-- Explicit nonvacuity: the standard first basis vector has zero constrained
variance for the zero covariance matrix. -/
theorem constrainedVariance_nonvacuity :
    constrainedVariance (fun _ _ => 0) ![1, 0, 0] ![1, 0, 0] = 0 := by
  apply constrainedVariance_e_zero
  norm_num [dot, Fin.sum_univ_succ]

end GeoLean.Physics.ConstrainedMagneticVariance

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Real.StarOrdered
import Mathlib.Tactic

/-!
Energy bounds for a finite-basis electronic Hamiltonian at fixed nuclear geometry. Transferring
them to the physical Hamiltonian requires a bound on basis and electronic-structure error.
-/

namespace GeoLean.Geochemistry.MolecularKinetics

open Matrix
open scoped Matrix

variable {Basis : Type*} [Fintype Basis]

/-- Real-basis expectation before normalization by the overlap. -/
def expectation (matrix : Matrix Basis Basis ℝ) (state : Basis → ℝ) : ℝ :=
  star state ⬝ᵥ (matrix *ᵥ state)

/-- Positivity of the shifted Hamiltonian certifies a lower bound on every
    state normalized by the overlap. A trial state can give an upper bound. -/
theorem energy_lower_bound (hamiltonian overlap : Matrix Basis Basis ℝ)
    (lower : ℝ) (certificate : (hamiltonian - lower • overlap).PosSemidef)
    (state : Basis → ℝ) (normalized : expectation overlap state = 1) :
    lower ≤ expectation hamiltonian state := by
  unfold expectation at normalized
  apply sub_nonneg.mp
  simpa only [expectation, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, normalized, mul_one] using certificate.2 state

/-- A normalized generalized eigenvector attains the lower bound when the
    same energy has a positive semidefinite shift. This checks a ground
    state within the chosen linear basis. -/
theorem ground_state_of_shift (hamiltonian overlap : Matrix Basis Basis ℝ)
    (energy : ℝ) (state : Basis → ℝ)
    (certificate : (hamiltonian - energy • overlap).PosSemidef)
    (normalized : expectation overlap state = 1)
    (eigenvector : hamiltonian *ᵥ state = energy • (overlap *ᵥ state)) :
    IsLeast (expectation hamiltonian '' {trial | expectation overlap trial = 1}) energy := by
  constructor
  · refine ⟨state, normalized, ?_⟩
    rw [expectation, eigenvector, dotProduct_smul, smul_eq_mul]
    change energy * expectation overlap state = energy
    rw [normalized, mul_one]
  · rintro _ ⟨trial, htrial, rfl⟩
    exact energy_lower_bound hamiltonian overlap energy certificate trial htrial

#print axioms energy_lower_bound
#print axioms ground_state_of_shift

end GeoLean.Geochemistry.MolecularKinetics

namespace GeoLean.Physics.FiniteBasisHamiltonian

export GeoLean.Geochemistry.MolecularKinetics (expectation energy_lower_bound ground_state_of_shift)

end GeoLean.Physics.FiniteBasisHamiltonian

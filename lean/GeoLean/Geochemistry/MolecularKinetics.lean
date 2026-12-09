import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Real.StarOrdered
import Mathlib.Tactic

/-!
# Finite-basis electronic energy and elementary reaction kinetics

The energy bounds apply to a supplied real Hamiltonian and overlap matrix at
fixed nuclear geometry. A bound for the finite representation still needs a
basis and electronic-structure error bound to transfer to the physical
Hamiltonian. The rate law uses a supplied positive prefactor and thermal
energy in the same units as the activation free energy.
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

/-- Elementary transition-state rate at the supplied activation free energy.
    The prefactor includes the transmission coefficient when one is used. -/
noncomputable def transitionRate (prefactor thermalEnergy barrier : ℝ) : ℝ :=
  prefactor * Real.exp (-barrier / thermalEnergy)

theorem transitionRate_pos {prefactor thermalEnergy barrier : ℝ}
    (positive : 0 < prefactor) :
    0 < transitionRate prefactor thermalEnergy barrier :=
  mul_pos positive (Real.exp_pos _)

theorem transitionRate_lt_of_barrier_lt {prefactor thermalEnergy lower higher : ℝ}
    (positivePrefactor : 0 < prefactor) (positiveThermalEnergy : 0 < thermalEnergy)
    (ordered : lower < higher) :
    transitionRate prefactor thermalEnergy higher < transitionRate prefactor thermalEnergy lower := by
  unfold transitionRate
  exact mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (neg_lt_neg ordered) positiveThermalEnergy))
    positivePrefactor

/-- With a common saddle and prefactor, the reversal work is the energy
    difference between the product and reactant in the given standard state. -/
theorem common_saddle_detailed_balance (prefactor : ℝ) {thermalEnergy : ℝ}
    (nonzero : thermalEnergy ≠ 0) (reactant saddle product : ℝ) :
    transitionRate prefactor thermalEnergy (saddle - reactant) =
      transitionRate prefactor thermalEnergy (saddle - product) *
        Real.exp (-(product - reactant) / thermalEnergy) := by
  unfold transitionRate
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  field_simp
  ring

namespace Xiao

/-- Silicon, aluminium, oxygen, hydrogen and charge in the explicitly shown
    cluster fragments. Atoms in unchanged surface terminations cancel. -/
structure SilicateFragment where
  silicon : ℤ
  aluminium : ℤ
  oxygen : ℤ
  hydrogen : ℤ
  charge : ℤ
  deriving DecidableEq

instance : Add SilicateFragment where
  add a b := ⟨a.silicon + b.silicon, a.aluminium + b.aluminium,
    a.oxygen + b.oxygen, a.hydrogen + b.hydrogen, a.charge + b.charge⟩

private def orthosilicicAcid : SilicateFragment := ⟨1, 0, 4, 4, 0⟩
private def hydroxide : SilicateFragment := ⟨0, 0, 1, 1, -1⟩
private def water : SilicateFragment := ⟨0, 0, 1, 2, 0⟩
private def hydronium : SilicateFragment := ⟨0, 0, 1, 3, 1⟩
private def pentacoordinateSilicate : SilicateFragment := ⟨1, 0, 5, 5, -1⟩
private def deprotonatedSilicate : SilicateFragment := ⟨1, 0, 4, 3, -1⟩

/-- Kubicki, Xiao and Lasaga (1993), abstract and reaction path. -/
theorem pentacoordinate_path_balanced :
    orthosilicicAcid + hydroxide = pentacoordinateSilicate ∧
    pentacoordinateSilicate = deprotonatedSilicate + water := by
  decide

/-- Kubicki, Xiao and Lasaga (1993), Table 1 MP2/6-31G* wavenumbers in cm⁻¹. -/
def pentacoordinateWavenumbers : List ℕ :=
  [154, 170, 263, 311, 366, 387, 404, 409, 425, 515, 585, 612, 635, 676,
    723, 819, 860, 998, 1037, 1055, 1066, 1160, 3785, 3796, 3800, 3834, 3845]

theorem pentacoordinate_reported_spectrum :
    pentacoordinateWavenumbers.length = 3 * (1 + 5 + 5) - 6 ∧
    ∀ mode : Fin pentacoordinateWavenumbers.length, 0 < pentacoordinateWavenumbers.get mode := by
  decide

/-- The reported numbers give positive curvature in every internal
    vibrational mode if the squared, converted wavenumbers are the
    eigenvalues of the mass-weighted Hessian on that subspace. -/
theorem pentacoordinate_reported_curvature {conversion : ℝ} (positive : 0 < conversion) :
    (Matrix.diagonal fun mode : Fin pentacoordinateWavenumbers.length =>
      (conversion * (pentacoordinateWavenumbers.get mode : ℝ))^2).PosDef := by
  apply Matrix.PosDef.diagonal
  intro mode
  have wavenumber : 0 < (pentacoordinateWavenumbers.get mode : ℝ) := by
    exact_mod_cast pentacoordinate_reported_spectrum.2 mode
  exact sq_pos_of_pos (mul_pos positive wavenumber)

/-- Xiao and Lasaga (1996), two net reactions in the abstract. -/
theorem quartz_alkaline_paths_balanced :
    (⟨2, 0, 7, 5, -1⟩ : SilicateFragment) + water =
      orthosilicicAcid + deprotonatedSilicate ∧
    (⟨2, 0, 7, 6, 0⟩ : SilicateFragment) + hydroxide =
      orthosilicicAcid + deprotonatedSilicate := by
  decide

/-- Xiao and Lasaga (1994), four hydrolysis reactions in the abstract.
    The two surface cation terminations persist through each reaction. -/
theorem silicate_acid_paths_balanced :
    (⟨2, 0, 1, 0, 0⟩ : SilicateFragment) + water =
      ⟨1, 0, 1, 1, 0⟩ + ⟨1, 0, 1, 1, 0⟩ ∧
    (⟨1, 1, 1, 0, 0⟩ : SilicateFragment) + water =
      ⟨1, 0, 1, 1, 0⟩ + ⟨0, 1, 1, 1, 0⟩ ∧
    (⟨2, 0, 1, 0, 0⟩ : SilicateFragment) + hydronium =
      ⟨1, 0, 1, 1, 0⟩ + ⟨1, 0, 1, 2, 1⟩ ∧
    (⟨1, 1, 1, 0, 0⟩ : SilicateFragment) + hydronium =
      ⟨1, 0, 1, 1, 0⟩ + ⟨0, 1, 1, 2, 1⟩ := by
  decide

/-- Xiao and Lasaga (1996), printed zero-point-corrected MP2 barriers in
    kcal/mol. Activation free energies and rate prefactors would require
    additional thermodynamic and kinetic inputs. -/
theorem quartz_printed_barriers_ordered :
    (449 / 100 : ℚ) < 1891 / 100 := by
  norm_num

/-- A column of a printed activation-energy table in kcal/mol. -/
structure BarrierTableEntry where
  electronic : ℚ
  zeroPointCorrection : ℚ
  corrected : ℚ

private def quartzFirstSaddle : Fin 3 → BarrierTableEntry :=
  ![⟨16.63, -0.57, 16.06⟩, ⟨21.60, -0.57, 21.03⟩, ⟨19.48, -0.57, 18.91⟩]

private def quartzSecondSaddle : Fin 3 → BarrierTableEntry :=
  ![⟨13.56, -2.00, 11.56⟩, ⟨5.68, -2.00, 3.68⟩, ⟨6.49, -2.00, 4.49⟩]

/-- Tables 4 and 5 of Xiao and Lasaga (1996). Reconstruct all six
    zero-point corrections and bound the corrected energy gap within each
    reported method. The two saddle energies use their respective precursors. -/
theorem quartz_barrier_table_arithmetic (method : Fin 3) :
    let first := quartzFirstSaddle method
    let second := quartzSecondSaddle method
    first.electronic + first.zeroPointCorrection = first.corrected ∧
      second.electronic + second.zeroPointCorrection = second.corrected ∧
      (4.50 : ℚ) ≤ first.corrected - second.corrected := by
  fin_cases method <;> norm_num [quartzFirstSaddle, quartzSecondSaddle]

end Xiao

#print axioms energy_lower_bound
#print axioms ground_state_of_shift
#print axioms transitionRate_pos
#print axioms transitionRate_lt_of_barrier_lt
#print axioms common_saddle_detailed_balance
#print axioms Xiao.pentacoordinate_path_balanced
#print axioms Xiao.pentacoordinate_reported_spectrum
#print axioms Xiao.pentacoordinate_reported_curvature
#print axioms Xiao.quartz_alkaline_paths_balanced
#print axioms Xiao.silicate_acid_paths_balanced
#print axioms Xiao.quartz_printed_barriers_ordered
#print axioms Xiao.quartz_barrier_table_arithmetic

end GeoLean.Geochemistry.MolecularKinetics

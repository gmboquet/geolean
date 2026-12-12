import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic

/-!
# Bounded two-dimensional Grad--Shafranov field algebra

The Cartesian invariant plane is `ℝ × ℝ`; there is deliberately no third
coordinate in the field model.  Partial derivatives are Fréchet derivatives
in the two coordinate directions.  The results are local conditional
identities, not existence, uniqueness, or numerical-stability theorems.

The Ampère sign convention is `μ₀ jz = ∂x By - ∂y Bx`, while the magnetic
potential convention is `Bx = ∂y A` and `By = -∂x A`.  Transverse pressure is
`Pt = p + Bz²/(2 μ₀)`.  Magnetohydrostatic balance determines `jz = dPt/dA`
only after a nonzero component of `∇A` (or the same closure independently)
is supplied.  This qualification is essential at points where `∇A = 0`.
-/

noncomputable section

namespace GeoLean.Physics.GradShafranov

/-- Positive scale factors for one coherent unit system.  The three product
laws respectively express `[B][L]=[A]`, `[μ₀][j][L]=[B]`, and
`[μ₀][p]=[B]²`.  No SI or figure-unit numerical conversion is selected. -/
def CoherentUnits (length potential field pressure current permeability : ℝ) : Prop :=
  0 < length ∧ 0 < potential ∧ 0 < field ∧ 0 < pressure ∧
    0 < current ∧ 0 < permeability ∧
    field * length = potential ∧
    permeability * current * length = field ∧
    permeability * pressure = field ^ 2

/-- The normalized coherent unit system is a nonvacuous instance. -/
theorem coherentUnits_normalized : CoherentUnits 1 1 1 1 1 1 := by
  norm_num [CoherentUnits]

/-- First partial derivative in the invariant-plane `x` direction. -/
def partialX (A : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  fderiv ℝ A q (1, 0)

/-- First partial derivative in the invariant-plane `y` direction. -/
def partialY (A : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  fderiv ℝ A q (0, 1)

/-- The two-dimensional scalar Laplacian used in Eq. (1). -/
def planeLaplacian (A : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  partialX (partialX A) q + partialY (partialY A) q

/-- Transverse pressure at one scalar potential value. -/
def transversePressureValue (mu0 p bz : ℝ) : ℝ :=
  p + bz ^ 2 / (2 * mu0)

/-- Transverse pressure as a field-line function of the scalar potential. -/
def transversePressure (mu0 : ℝ) (p bz : ℝ → ℝ) (a : ℝ) : ℝ :=
  transversePressureValue mu0 (p a) (bz a)

/-- Pressure recovered from transverse pressure and axial magnetic pressure. -/
theorem pressure_eq_transversePressure_sub_axial (mu0 p bz : ℝ) :
    p = transversePressureValue mu0 p bz - bz ^ 2 / (2 * mu0) := by
  unfold transversePressureValue
  ring

/-- Exact differentiability of the transverse-pressure constitutive law. -/
theorem transversePressure_hasDerivAt {mu0 dp db a : ℝ} {p bz : ℝ → ℝ}
    (hp : HasDerivAt p dp a) (hb : HasDerivAt bz db a) :
    HasDerivAt (transversePressure mu0 p bz)
      (dp + (db * bz a + bz a * db) / (2 * mu0)) a := by
  unfold transversePressure transversePressureValue
  simpa only [Pi.add_apply, Pi.mul_apply, Pi.div_apply, pow_two] using
    hp.add ((hb.mul hb).div_const (2 * mu0))

/-- Divergence of the transverse `B(A)` field vanishes when mixed partials
commute.  This is magnetic Gauss's law in the declared invariant plane. -/
theorem transverse_magneticGauss (A : ℝ × ℝ → ℝ) (q : ℝ × ℝ)
    (mixed : partialX (partialY A) q = partialY (partialX A) q) :
    partialX (partialY A) q + partialY (fun r => -partialX A r) q = 0 := by
  have hneg : partialY (fun r => -partialX A r) q = -partialY (partialX A) q := by
    unfold partialY
    rw [show (fun r => -partialX A r) = -partialX A by rfl]
    rw [fderiv_neg]
    simp
  rw [hneg, mixed]
  ring

/-- The `x` component of magnetohydrostatic balance, together with the two
field-line chain rules and a nonzero `∂x A`, gives the axial-current closure.
No claim is made when `∂x A = 0`. -/
theorem current_eq_transversePressure_derivative_of_balance_x
    (mu0 ax bzx px jz bz ptDerivative pDerivative bzDerivative : ℝ)
    (hmu0 : mu0 ≠ 0) (hax : ax ≠ 0)
    (balance : mu0 * px = mu0 * jz * ax - bz * bzx)
    (pressureChain : px = pDerivative * ax)
    (axialChain : bzx = bzDerivative * ax)
    (pressureDerivative : ptDerivative = pDerivative + bz * bzDerivative / mu0) :
    jz = ptDerivative := by
  rw [pressureChain, axialChain] at balance
  rw [pressureDerivative]
  have hfactor : mu0 * (jz - (pDerivative + bz * bzDerivative / mu0)) * ax = 0 := by
    field_simp [hmu0]
    linear_combination -balance
  have hzero : jz - (pDerivative + bz * bzDerivative / mu0) = 0 := by
    rcases mul_eq_zero.mp hfactor with h | h
    · exact (mul_eq_zero.mp h).resolve_left hmu0
    · exact (hax h).elim
  exact sub_eq_zero.mp hzero

/-- The same closure follows from the `y` balance when `∂y A ≠ 0`. -/
theorem current_eq_transversePressure_derivative_of_balance_y
    (mu0 ay bzy py jz bz ptDerivative pDerivative bzDerivative : ℝ)
    (hmu0 : mu0 ≠ 0) (hay : ay ≠ 0)
    (balance : mu0 * py = mu0 * jz * ay - bz * bzy)
    (pressureChain : py = pDerivative * ay)
    (axialChain : bzy = bzDerivative * ay)
    (pressureDerivative : ptDerivative = pDerivative + bz * bzDerivative / mu0) :
    jz = ptDerivative := by
  exact current_eq_transversePressure_derivative_of_balance_x
    mu0 ay bzy py jz bz ptDerivative pDerivative bzDerivative
    hmu0 hay balance pressureChain axialChain pressureDerivative

/-- Ampère's law and the field-line current closure give Eq. (1), including
both printed right-hand forms. -/
theorem gradShafranov_of_ampere_closure
    (mu0 jz : ℝ) (A : ℝ × ℝ → ℝ) (pt : ℝ → ℝ) (q : ℝ × ℝ)
    (ampere : mu0 * jz = -planeLaplacian A q)
    (closure : jz = deriv pt (A q)) :
    planeLaplacian A q = -mu0 * deriv pt (A q) ∧
      planeLaplacian A q = -mu0 * jz := by
  have hfield : planeLaplacian A q = -mu0 * jz := by
    linear_combination ampere
  exact ⟨by rw [hfield, closure], hfield⟩

/-- Full local bridge from the `x` magnetohydrostatic balance to Eq. (1).
The derivative-chain premises and nonzero gradient are explicit; Ampère's law
is supplied in its current-bearing vector-potential form. -/
theorem gradShafranov_of_magnetohydrostaticBalance_x
    (mu0 jz bz ptDerivative pDerivative bzDerivative : ℝ)
    (A : ℝ × ℝ → ℝ) (pt : ℝ → ℝ) (q : ℝ × ℝ)
    (hmu0 : mu0 ≠ 0) (hax : partialX A q ≠ 0)
    (balance : mu0 * pDerivative * partialX A q =
      mu0 * jz * partialX A q - bz * (bzDerivative * partialX A q))
    (pressureDerivative : ptDerivative = pDerivative + bz * bzDerivative / mu0)
    (derivativeValue : deriv pt (A q) = ptDerivative)
    (ampere : mu0 * jz = -planeLaplacian A q) :
    planeLaplacian A q = -mu0 * deriv pt (A q) ∧
      planeLaplacian A q = -mu0 * jz := by
  have closure : jz = deriv pt (A q) := by
    rw [derivativeValue]
    exact current_eq_transversePressure_derivative_of_balance_x
      mu0 (partialX A q) (bzDerivative * partialX A q)
      (pDerivative * partialX A q) jz bz ptDerivative pDerivative bzDerivative
      hmu0 hax (by simpa only [mul_assoc] using balance) rfl rfl pressureDerivative
  exact gradShafranov_of_ampere_closure mu0 jz A pt q ampere closure

/-- Differentiable field-line pressure and axial-field laws, combined with
magnetohydrostatic balance and Ampère's law, yield the Grad--Shafranov field
equation.  This is the strongest local derivation in this module; all units,
chain rules, and the nonzero invariant-plane gradient remain explicit. -/
theorem gradShafranov_of_differentiable_balance
    (mu0 jz pDerivative bzDerivative : ℝ)
    (A : ℝ × ℝ → ℝ) (p bz : ℝ → ℝ) (q : ℝ × ℝ)
    (hmu0 : mu0 ≠ 0) (hax : partialX A q ≠ 0)
    (pressureDifferentiable : HasDerivAt p pDerivative (A q))
    (axialDifferentiable : HasDerivAt bz bzDerivative (A q))
    (balance : mu0 * pDerivative * partialX A q =
      mu0 * jz * partialX A q - bz (A q) * (bzDerivative * partialX A q))
    (ampere : mu0 * jz = -planeLaplacian A q) :
    planeLaplacian A q =
        -mu0 * deriv (transversePressure mu0 p bz) (A q) ∧
      planeLaplacian A q = -mu0 * jz := by
  let ptDerivative := pDerivative + bz (A q) * bzDerivative / mu0
  have hderivative := transversePressure_hasDerivAt (mu0 := mu0)
    pressureDifferentiable axialDifferentiable
  have derivativeValue : deriv (transversePressure mu0 p bz) (A q) = ptDerivative := by
    rw [hderivative.deriv]
    dsimp only [ptDerivative]
    field_simp [hmu0]
    ring
  exact gradShafranov_of_magnetohydrostaticBalance_x
    mu0 jz (bz (A q)) ptDerivative pDerivative bzDerivative
    A (transversePressure mu0 p bz) q hmu0 hax balance rfl derivativeValue ampere

/-- A constant potential with constant transverse pressure is a concrete
nonvacuous field model satisfying Ampère/closure with `jz = 0`.  It is a
mathematical witness, not a reconstructed magnetopause. -/
theorem constant_field_nonvacuity :
    let A : ℝ × ℝ → ℝ := fun _ => 0
    let pt : ℝ → ℝ := fun _ => 0
    let q : ℝ × ℝ := (3, 4)
    planeLaplacian A q = -1 * deriv pt (A q) ∧
      planeLaplacian A q = -1 * (0 : ℝ) := by
  dsimp only
  apply gradShafranov_of_ampere_closure 1 0
    (fun _ : ℝ × ℝ => 0) (fun _ => 0) (3, 4)
  · have hx : partialX (fun _ : ℝ × ℝ => 0) = fun _ => 0 := by
      funext r
      simp [partialX]
    have hy : partialY (fun _ : ℝ × ℝ => 0) = fun _ => 0 := by
      funext r
      simp [partialY]
    simp [planeLaplacian, hx, hy, partialX, partialY]
  · simp

end GeoLean.Physics.GradShafranov

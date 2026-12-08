import Mathlib.Tactic.Ring

/-! Exact algebraic norm conservation for a two-state Schrödinger generator.

Real and imaginary components are rational symbolic coordinates. The shared
off-diagonal coupling makes the Hamiltonian real symmetric (Hermitian).
The derivative represents i ∂t ψ = H ψ. This establishes zero instantaneous
norm rate, not existence of a time trajectory, discretization accuracy,
material Hamiltonian, or a quantum interpretation of an Earth-science datum.
-/

namespace GeoLean.Physics.TwoStateSchrodinger

structure State where
  real₁ : ℚ
  imag₁ : ℚ
  real₂ : ℚ
  imag₂ : ℚ
  deriving DecidableEq, Repr

structure HermitianHamiltonian where
  diagonal₁ : ℚ
  diagonal₂ : ℚ
  coupling : ℚ
  deriving DecidableEq, Repr

/-- Component form of ∂t ψ = -i H ψ for a real symmetric 2×2 H. -/
def schrodingerDerivative (h : HermitianHamiltonian) (s : State) : State :=
  { real₁ := h.diagonal₁ * s.imag₁ + h.coupling * s.imag₂
    imag₁ := -(h.diagonal₁ * s.real₁ + h.coupling * s.real₂)
    real₂ := h.coupling * s.imag₁ + h.diagonal₂ * s.imag₂
    imag₂ := -(h.coupling * s.real₁ + h.diagonal₂ * s.real₂) }

def squaredNorm (s : State) : ℚ :=
  s.real₁ ^ 2 + s.imag₁ ^ 2 + s.real₂ ^ 2 + s.imag₂ ^ 2

/-- The differential of squared norm in the direction of a state derivative. -/
def squaredNormRate (s tangent : State) : ℚ :=
  2 * (s.real₁ * tangent.real₁ + s.imag₁ * tangent.imag₁ +
       s.real₂ * tangent.real₂ + s.imag₂ * tangent.imag₂)

/-- Hermiticity cancels every cross term in the probability-norm rate. -/
theorem schrodinger_squaredNormRate_zero (h : HermitianHamiltonian) (s : State) :
    squaredNormRate s (schrodingerDerivative h s) = 0 := by
  unfold squaredNormRate schrodingerDerivative
  ring

#print axioms schrodinger_squaredNormRate_zero

end GeoLean.Physics.TwoStateSchrodinger

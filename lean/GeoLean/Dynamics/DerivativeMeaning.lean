import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! Ordinary derivatives of a source-selected smooth scalar profile. -/
namespace GeoLean.Dynamics.DerivativeMeaning

structure Affine where
  slope : ℚ
  offset : ℚ
  deriving DecidableEq

noncomputable def Affine.at (affine : Affine) (point : ℝ) : ℝ :=
  (affine.slope : ℝ) * point + (affine.offset : ℝ)

structure Quadratic where
  square : ℚ
  linear : ℚ
  offset : ℚ
  deriving DecidableEq

noncomputable def Quadratic.at (quadratic : Quadratic) (point : ℝ) : ℝ :=
  (quadratic.square : ℝ) * point ^ 2 + (quadratic.linear : ℝ) * point + (quadratic.offset : ℝ)

def Quadratic.derivative (quadratic : Quadratic) : Affine :=
  ⟨2 * quadratic.square, quadratic.linear⟩

/-- The analytic derivative is derived from the exact primal coefficients. -/
theorem Quadratic.hasDerivAt (quadratic : Quadratic) (point : ℝ) :
    HasDerivAt quadratic.at (quadratic.derivative.at point) point := by
  have sq := ((hasDerivAt_id point).pow 2).const_mul (quadratic.square : ℝ)
  have lin := (hasDerivAt_id point).const_mul (quadratic.linear : ℝ)
  have calculated := (sq.add lin).add_const (quadratic.offset : ℝ)
  convert calculated using 1
  simp [Affine.at, Quadratic.derivative]
  ring

theorem Quadratic.derivative_unique (quadratic : Quadratic) (point sensitivity : ℝ)
    (evidence : HasDerivAt quadratic.at sensitivity point) :
    sensitivity = quadratic.derivative.at point :=
  evidence.unique (quadratic.hasDerivAt point)

#print axioms Quadratic.hasDerivAt
#print axioms Quadratic.derivative_unique

end GeoLean.Dynamics.DerivativeMeaning

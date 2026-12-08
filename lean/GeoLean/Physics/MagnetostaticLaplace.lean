import Mathlib

/-!
# Source-free magnetostatic scalar-potential reduction

On a source-free, simply connected, static region, `curl H = 0` permits a
scalar potential `H = -grad Phi`. For homogeneous nonzero permeability,
`B = mu H` and Gauss's magnetic law `div B = 0` imply `Delta Phi = 0`.

The local scalar theorem below exposes the second-derivative constitutive
identity as a premise. It does not infer a scalar potential from curl-free H,
prove regularity of Phi, choose a geological domain, material composition or
boundary conditions, or validate a measured anomaly.
-/

namespace GeoLean.Physics.MagnetostaticLaplace

/-- Pointwise Cartesian second derivatives of a twice-differentiable scalar
potential. The source determines the chart, units and differentiability. -/
structure SecondDerivatives where
  xx : ℝ
  yy : ℝ
  zz : ℝ

def laplacian (hessian : SecondDerivatives) : ℝ :=
  hessian.xx + hessian.yy + hessian.zz

/-- Magnetic Gauss law, homogeneous linear constitutive closure, and the
scalar-potential representation imply a harmonic potential at this point.
The nonzero permeability condition cannot be dropped. -/
theorem laplacian_zero_of_gauss_magnetic
    (permeability divB : ℝ) (hessian : SecondDerivatives)
    (gaussMagnetic : divB = 0)
    (homogeneousScalarPotential :
      divB = -permeability * laplacian hessian)
    (nonzeroPermeability : permeability ≠ 0) :
    laplacian hessian = 0 := by
  have productZero : permeability * laplacian hessian = 0 := by
    linarith
  exact (mul_eq_zero.mp productZero).resolve_left nonzeroPermeability

/-- The three separated second-derivative factors of a horizontal Fourier
mode close the harmonic equation when the vertical decay wavenumber obeys
`q² = k² + ell²`. This is an algebraic check of the mode's dispersion
relation; derivative identities and boundary data are separate obligations. -/
theorem separated_mode_laplacian_zero
    (k ell q fieldValue : ℝ)
    (dispersion : q ^ 2 = k ^ 2 + ell ^ 2) :
    (-k ^ 2 * fieldValue) + (-ell ^ 2 * fieldValue) +
      q ^ 2 * fieldValue = 0 := by
  rw [dispersion]
  ring

#print axioms laplacian_zero_of_gauss_magnetic
#print axioms separated_mode_laplacian_zero

end GeoLean.Physics.MagnetostaticLaplace

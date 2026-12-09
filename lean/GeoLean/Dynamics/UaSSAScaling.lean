import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Úa shallow ice stream vertical-momentum scaling

The Úa Compendium v2019b, Chapter 11, physical PDF page 126 (printed page
114), gives a scaled vertical momentum equation with horizontal shear-gradient
terms multiplied by the square of the aspect ratio `delta`. The following
theorems state the exact residual produced when those terms are omitted and
bound it under an explicit dimensionless gradient bound. They do not establish
that any particular Antarctic geometry has the required small aspect ratio or
gradient bound, nor derive the complete SSA system.
-/

namespace GeoLean.Dynamics.UaSSAScaling

/-- Exact residual of the reduced vertical momentum balance from the full
scaled relation in the compendium's Eq. (11.16). -/
theorem vertical_momentum_reduction_residual
    (delta horizontalShearGradientX horizontalShearGradientY
      verticalStressGradient verticalGravity : ℝ)
    (scaledVerticalMomentum :
      delta ^ 2 * (horizontalShearGradientX + horizontalShearGradientY) +
        verticalStressGradient = verticalGravity) :
    verticalStressGradient - verticalGravity =
      -(delta ^ 2 *
        (horizontalShearGradientX + horizontalShearGradientY)) := by
  linarith

/-- Under a bounded dimensionless shear-gradient sum and an aspect ratio at
most `epsilon`, the omitted vertical-momentum term is at most
`epsilon² × bound`. No claim is made that this bound is small in the actual
LARMIP-2 Úa configuration without measured model-specific values. -/
theorem vertical_momentum_reduction_error_bound
    (delta epsilon horizontalShearGradientX horizontalShearGradientY
      verticalStressGradient verticalGravity bound : ℝ)
    (scaledVerticalMomentum :
      delta ^ 2 * (horizontalShearGradientX + horizontalShearGradientY) +
        verticalStressGradient = verticalGravity)
    (deltaNonnegative : 0 ≤ delta)
    (epsilonNonnegative : 0 ≤ epsilon)
    (deltaSmall : delta ≤ epsilon)
    (gradientBound :
      |horizontalShearGradientX + horizontalShearGradientY| ≤ bound)
    (boundNonnegative : 0 ≤ bound) :
    |verticalStressGradient - verticalGravity| ≤ epsilon ^ 2 * bound := by
  have hresidual := vertical_momentum_reduction_residual
    delta horizontalShearGradientX horizontalShearGradientY
    verticalStressGradient verticalGravity scaledVerticalMomentum
  have hdeltaSquare : delta ^ 2 ≤ epsilon ^ 2 := by nlinarith
  calc
    |verticalStressGradient - verticalGravity| =
        delta ^ 2 *
          |horizontalShearGradientX + horizontalShearGradientY| := by
            rw [hresidual, abs_neg, abs_mul, abs_pow, abs_of_nonneg deltaNonnegative]
    _ ≤ delta ^ 2 * bound :=
      mul_le_mul_of_nonneg_left gradientBound (sq_nonneg delta)
    _ ≤ epsilon ^ 2 * bound :=
      mul_le_mul_of_nonneg_right hdeltaSquare boundNonnegative

#print axioms vertical_momentum_reduction_residual
#print axioms vertical_momentum_reduction_error_bound

end GeoLean.Dynamics.UaSSAScaling

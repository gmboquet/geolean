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

/-- Chain rule for one coordinate slice of a nondimensionalized stress field.
Other coordinates are held fixed; this is the analytic source of the
derivative-scaling identities used below. -/
theorem derivative_of_scaled_stress_slice
    (scaledField : ℝ → ℝ) (fieldScale coordinateScale x scaledSlope : ℝ)
    (scaledDerivative :
      HasDerivAt scaledField scaledSlope (x / coordinateScale)) :
    HasDerivAt
      (fun physicalCoordinate =>
        fieldScale * scaledField (physicalCoordinate / coordinateScale))
      ((fieldScale / coordinateScale) * scaledSlope) x := by
  have hcoordinate :
      HasDerivAt (fun q : ℝ => q / coordinateScale)
        (1 / coordinateScale) x := by
    exact (hasDerivAt_id x).div_const coordinateScale
  have hcomposition := scaledDerivative.comp x hcoordinate
  convert hcomposition.const_mul fieldScale using 1
  ring

/-- The vertical component of 3-D linear momentum balance, under the
compendium's coordinate and stress scales, gives its dimensionless Eq. (11.16).
The derivative-scaling identities are explicit premises representing the
chain rule, and positive physical scales allow cancellation. -/
theorem scaled_vertical_momentum_from_field_balance
    (delta horizontalLength rho gravity stressScale
      physicalShearGradientX physicalShearGradientY
      physicalVerticalStressGradient scaledShearGradientX
      scaledShearGradientY scaledVerticalStressGradient cosineTilt : ℝ)
    (deltaPositive : 0 < delta)
    (lengthPositive : 0 < horizontalLength)
    (rhoPositive : 0 < rho)
    (gravityPositive : 0 < gravity)
    (stressScaleLaw : stressScale = rho * gravity * delta * horizontalLength)
    (physicalVerticalMomentum :
      physicalShearGradientX + physicalShearGradientY +
        physicalVerticalStressGradient = rho * gravity * cosineTilt)
    (scaleX : physicalShearGradientX * horizontalLength =
      stressScale * delta * scaledShearGradientX)
    (scaleY : physicalShearGradientY * horizontalLength =
      stressScale * delta * scaledShearGradientY)
    (scaleZ : physicalVerticalStressGradient * delta * horizontalLength =
      stressScale * scaledVerticalStressGradient) :
    delta ^ 2 * (scaledShearGradientX + scaledShearGradientY) +
      scaledVerticalStressGradient = cosineTilt := by
  have stressScaleNonzero : stressScale ≠ 0 := by
    rw [stressScaleLaw]
    positivity
  have hscaled :
      stressScale *
        (delta ^ 2 * (scaledShearGradientX + scaledShearGradientY) +
          scaledVerticalStressGradient) = stressScale * cosineTilt := by
    calc
      _ = delta * horizontalLength *
          (physicalShearGradientX + physicalShearGradientY +
            physicalVerticalStressGradient) := by
              nlinarith [congrArg (fun v : ℝ => delta * v) scaleX,
                congrArg (fun v : ℝ => delta * v) scaleY, scaleZ]
      _ = delta * horizontalLength * (rho * gravity * cosineTilt) := by
        rw [physicalVerticalMomentum]
      _ = stressScale * cosineTilt := by rw [stressScaleLaw]; ring
  exact (mul_left_cancel₀ stressScaleNonzero hscaled)

/-- Horizontal x-momentum balance becomes Eq. (11.14) after the source's
stress and coordinate scaling. Multiplying by `delta` avoids an unnecessary
division in the theorem statement; since `delta > 0`, this is equivalent to
the source's `-sin(alpha)/delta` right-hand side. -/
theorem scaled_x_momentum_from_field_balance
    (delta horizontalLength rho gravity stressScale
      physicalNormalGradientX physicalShearGradientY
      physicalShearGradientZ scaledNormalGradientX
      scaledShearGradientY scaledShearGradientZ sineTilt : ℝ)
    (lengthPositive : 0 < horizontalLength)
    (rhoPositive : 0 < rho)
    (gravityPositive : 0 < gravity)
    (stressScaleLaw : stressScale = rho * gravity * delta * horizontalLength)
    (physicalHorizontalMomentum :
      physicalNormalGradientX + physicalShearGradientY +
        physicalShearGradientZ = -(rho * gravity * sineTilt))
    (scaleX : physicalNormalGradientX * horizontalLength =
      stressScale * scaledNormalGradientX)
    (scaleY : physicalShearGradientY * horizontalLength =
      stressScale * scaledShearGradientY)
    (scaleZ : physicalShearGradientZ * horizontalLength =
      stressScale * scaledShearGradientZ) :
    delta * (scaledNormalGradientX + scaledShearGradientY +
      scaledShearGradientZ) = -sineTilt := by
  have factorNonzero : rho * gravity * horizontalLength ≠ 0 := by positivity
  have hscaled :
      (rho * gravity * horizontalLength) *
        (delta * (scaledNormalGradientX + scaledShearGradientY +
          scaledShearGradientZ)) =
      (rho * gravity * horizontalLength) * (-sineTilt) := by
    calc
      _ = stressScale * (scaledNormalGradientX + scaledShearGradientY +
            scaledShearGradientZ) := by rw [stressScaleLaw]; ring
      _ = horizontalLength * (physicalNormalGradientX +
            physicalShearGradientY + physicalShearGradientZ) := by
              nlinarith [scaleX, scaleY, scaleZ]
      _ = (rho * gravity * horizontalLength) * (-sineTilt) := by
        rw [physicalHorizontalMomentum]
        ring
  exact mul_left_cancel₀ factorNonzero hscaled

/-- Horizontal y-momentum balance gives the zero-right-hand-side scaled
equation (11.15) under the same coordinate scaling. -/
theorem scaled_y_momentum_from_field_balance
    (horizontalLength stressScale physicalShearGradientX
      physicalNormalGradientY physicalShearGradientZ
      scaledShearGradientX scaledNormalGradientY
      scaledShearGradientZ : ℝ)
    (stressScaleNonzero : stressScale ≠ 0)
    (physicalHorizontalMomentum :
      physicalShearGradientX + physicalNormalGradientY +
        physicalShearGradientZ = 0)
    (scaleX : physicalShearGradientX * horizontalLength =
      stressScale * scaledShearGradientX)
    (scaleY : physicalNormalGradientY * horizontalLength =
      stressScale * scaledNormalGradientY)
    (scaleZ : physicalShearGradientZ * horizontalLength =
      stressScale * scaledShearGradientZ) :
    scaledShearGradientX + scaledNormalGradientY +
      scaledShearGradientZ = 0 := by
  have hscaled :
      stressScale * (scaledShearGradientX + scaledNormalGradientY +
        scaledShearGradientZ) = 0 := by
    calc
      _ = horizontalLength * (physicalShearGradientX +
            physicalNormalGradientY + physicalShearGradientZ) := by
              nlinarith [scaleX, scaleY, scaleZ]
      _ = 0 := by rw [physicalHorizontalMomentum]; ring
  exact (mul_eq_zero.mp hscaled).resolve_left stressScaleNonzero

/-- Division form of the source's x-momentum Eq. (11.14), with the positive
aspect ratio made explicit. -/
theorem scaled_x_momentum_source_form
    (delta normalGradientX shearGradientY shearGradientZ sineTilt : ℝ)
    (deltaPositive : 0 < delta)
    (scaledBalance :
      delta * (normalGradientX + shearGradientY + shearGradientZ) =
        -sineTilt) :
    normalGradientX + shearGradientY + shearGradientZ =
      -sineTilt / delta := by
  apply (eq_div_iff (ne_of_gt deltaPositive)).2
  nlinarith [scaledBalance]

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

/-- Composed proof from the 3-D vertical momentum field balance to a bound
on the reduced SSA vertical equation. It still requires the source's
coordinate/stress derivative scalings and a model-specific gradient bound. -/
theorem vertical_reduction_error_bound_from_field_balance
    (delta epsilon horizontalLength rho gravity stressScale
      physicalShearGradientX physicalShearGradientY
      physicalVerticalStressGradient scaledShearGradientX
      scaledShearGradientY scaledVerticalStressGradient cosineTilt bound : ℝ)
    (deltaPositive : 0 < delta)
    (epsilonNonnegative : 0 ≤ epsilon)
    (deltaSmall : delta ≤ epsilon)
    (lengthPositive : 0 < horizontalLength)
    (rhoPositive : 0 < rho)
    (gravityPositive : 0 < gravity)
    (stressScaleLaw : stressScale = rho * gravity * delta * horizontalLength)
    (physicalVerticalMomentum :
      physicalShearGradientX + physicalShearGradientY +
        physicalVerticalStressGradient = rho * gravity * cosineTilt)
    (scaleX : physicalShearGradientX * horizontalLength =
      stressScale * delta * scaledShearGradientX)
    (scaleY : physicalShearGradientY * horizontalLength =
      stressScale * delta * scaledShearGradientY)
    (scaleZ : physicalVerticalStressGradient * delta * horizontalLength =
      stressScale * scaledVerticalStressGradient)
    (gradientBound :
      |scaledShearGradientX + scaledShearGradientY| ≤ bound)
    (boundNonnegative : 0 ≤ bound) :
    |scaledVerticalStressGradient - cosineTilt| ≤
      epsilon ^ 2 * bound := by
  have hscaled := scaled_vertical_momentum_from_field_balance
    delta horizontalLength rho gravity stressScale
    physicalShearGradientX physicalShearGradientY
    physicalVerticalStressGradient scaledShearGradientX
    scaledShearGradientY scaledVerticalStressGradient cosineTilt
    deltaPositive lengthPositive rhoPositive gravityPositive
    stressScaleLaw physicalVerticalMomentum scaleX scaleY scaleZ
  exact vertical_momentum_reduction_error_bound
    delta epsilon scaledShearGradientX scaledShearGradientY
    scaledVerticalStressGradient cosineTilt bound hscaled
    (le_of_lt deltaPositive) epsilonNonnegative deltaSmall
    gradientBound boundNonnegative

#print axioms vertical_momentum_reduction_residual
#print axioms vertical_momentum_reduction_error_bound
#print axioms scaled_vertical_momentum_from_field_balance
#print axioms scaled_x_momentum_from_field_balance
#print axioms scaled_y_momentum_from_field_balance
#print axioms scaled_x_momentum_source_form
#print axioms vertical_reduction_error_bound_from_field_balance
#print axioms derivative_of_scaled_stress_slice

end GeoLean.Dynamics.UaSSAScaling

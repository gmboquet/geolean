import GeoLean.Numerics.HeldTransportEntropy

/-! A shorter transport support at exact vacuum keeps the native opening
and both oriented face rates fixed. A new native trajectory need not
retain those rates on its later substeps. -/

namespace GeoLean.Numerics.DryOpeningEntropyRefinement

open GeoLean.Dynamics.DryInflowFaceEntropy (stateEnergy)
open GeoLean.Numerics.HeldTransportEntropy (vacuum_gains_energy hydrostaticCurvature)

noncomputable def frozenResidual
    (gravity bed depthRate eastRate northRate area outward span : ℝ) : ℝ :=
  area * stateEnergy gravity bed (span * depthRate) (span * eastRate) (span * northRate) +
    span * outward

theorem shortened_vacuum_residual
    (gravity bed depthRate eastRate northRate area outward span fraction : ℝ)
    (arrivingWater : 0 < depthRate) (positiveSpan : 0 < span) (positiveFraction : 0 < fraction) :
    frozenResidual gravity bed depthRate eastRate northRate area outward (fraction * span) =
      fraction * frozenResidual gravity bed depthRate eastRate northRate area outward span -
        fraction * (1 - fraction) * (area * gravity * (span * depthRate) ^ 2 / 2) := by
  unfold frozenResidual
  rw [vacuum_gains_energy gravity bed depthRate eastRate northRate (fraction * span)
      arrivingWater (mul_pos positiveFraction positiveSpan),
    vacuum_gains_energy gravity bed depthRate eastRate northRate span arrivingWater positiveSpan]
  unfold hydrostaticCurvature
  ring

end GeoLean.Numerics.DryOpeningEntropyRefinement

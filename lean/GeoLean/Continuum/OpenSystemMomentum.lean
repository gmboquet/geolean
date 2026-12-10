import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Momentum carried across an open boundary

For finitely many outgoing streams, the derivative of the total momentum
inventory balances applied force and momentum lost with the outgoing mass.
The outflow velocities in that balance are inertial. The acceleration
equation uses velocities relative to the body after cancellation with the
mass-inventory derivative.
-/

namespace GeoLean.Continuum.OpenSystemMomentum

open scoped BigOperators

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem acceleration_of_outflow
    (streams : Finset ι) (massFlux : ι → ℝ) (relativeVelocity : ι → E)
    (mass : ℝ → ℝ) (velocity : ℝ → E) (time : ℝ) (acceleration force : E)
    (massBalance : HasDerivAt mass (-∑ i ∈ streams, massFlux i) time)
    (velocityDerivative : HasDerivAt velocity acceleration time)
    (momentumBalance : HasDerivAt (fun t => mass t • velocity t)
      (force - ∑ i ∈ streams, massFlux i • (velocity time + relativeVelocity i)) time) :
    mass time • acceleration =
      force - ∑ i ∈ streams, massFlux i • relativeVelocity i := by
  have balance := (massBalance.smul velocityDerivative).unique momentumBalance
  simp only [neg_smul, smul_add, Finset.sum_add_distrib, Finset.sum_smul] at balance
  calc
    mass time • acceleration =
        (mass time • acceleration + -(∑ i ∈ streams, massFlux i • velocity time)) +
          ∑ i ∈ streams, massFlux i • velocity time := by abel
    _ = force - ∑ i ∈ streams, massFlux i • relativeVelocity i := by
      rw [balance]
      abel

theorem recoil_magnitude
    (streams : Finset ι) (massFlux : ι → ℝ) (relativeVelocity : ι → E)
    (mass : ℝ) (acceleration appliedAcceleration : E) (massNonneg : 0 ≤ mass)
    (balance : mass • acceleration =
      mass • appliedAcceleration - ∑ i ∈ streams, massFlux i • relativeVelocity i) :
    mass * ‖acceleration - appliedAcceleration‖ =
      ‖∑ i ∈ streams, massFlux i • relativeVelocity i‖ := by
  have relativeBalance :
      mass • (acceleration - appliedAcceleration) =
        -(∑ i ∈ streams, massFlux i • relativeVelocity i) := by
    rw [smul_sub, balance]
    abel
  simpa [norm_smul, Real.norm_of_nonneg massNonneg] using
    congrArg (fun vector : E => ‖vector‖) relativeBalance

theorem outflow_momentum_le_total_flux_mul_speed
    (streams : Finset ι) (massFlux : ι → ℝ) (relativeVelocity : ι → E)
    (speed : ℝ) (fluxNonneg : ∀ i ∈ streams, 0 ≤ massFlux i)
    (speedBound : ∀ i ∈ streams, ‖relativeVelocity i‖ ≤ speed) :
    ‖∑ i ∈ streams, massFlux i • relativeVelocity i‖ ≤
      (∑ i ∈ streams, massFlux i) * speed := by
  calc
    _ ≤ ∑ i ∈ streams, ‖massFlux i • relativeVelocity i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ streams, massFlux i * speed :=
      Finset.sum_le_sum fun i hi => by
        rw [norm_smul, Real.norm_of_nonneg (fluxNonneg i hi)]
        exact mul_le_mul_of_nonneg_left (speedBound i hi) (fluxNonneg i hi)
    _ = _ := (Finset.sum_mul ..).symm

#print axioms acceleration_of_outflow
#print axioms recoil_magnitude
#print axioms outflow_momentum_le_total_flux_mul_speed

end GeoLean.Continuum.OpenSystemMomentum

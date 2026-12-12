import GeoLean.Physics.GradShafranov
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Exact trajectory integrals and spatial Cauchy data

These theorems prove the printed integral relations from derivative and
integrability premises.  They do not choose a quadrature rule, interpolate
spacecraft measurements, or assert convergence of a spatial Cauchy solver.
The curved-path result uses the source signs
`-By * vx + Bx * vy`, with `Bx = ∂y A` and `By = -∂x A`.
-/

noncomputable section

namespace GeoLean.Physics.GradShafranovTrajectory

open GeoLean.Physics.GradShafranov
open MeasureTheory Set

/-- Integrand in the curved-trajectory potential equation. -/
def trajectoryIntegrand (bx bY vx vy : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(bY t * vx t) + bx t * vy t

/-- Eq. (2): the tangential-field derivative law gives the definite spatial
potential integral.  The normalization `a 0 = 0` is separate and explicit. -/
theorem constantHT_potential_integral (a bY : ℝ → ℝ) (x : ℝ)
    (derivativeLaw : ∀ ξ ∈ uIcc 0 x, HasDerivAt a (-bY ξ) ξ)
    (integrable : IntervalIntegrable bY volume 0 x) :
    a x - a 0 = -∫ ξ in 0..x, bY ξ := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt derivativeLaw integrable.neg
  rw [intervalIntegral.integral_neg] at h
  exact h.symm

/-- Eq. (2) with the source's implicit zero normalization made explicit. -/
theorem constantHT_potential_integral_zero (a bY : ℝ → ℝ) (x : ℝ)
    (derivativeLaw : ∀ ξ ∈ uIcc 0 x, HasDerivAt a (-bY ξ) ξ)
    (integrable : IntervalIntegrable bY volume 0 x)
    (normalization : a 0 = 0) :
    a x = -∫ ξ in 0..x, bY ξ := by
  have h := constantHT_potential_integral a bY x derivativeLaw integrable
  rw [normalization, sub_zero] at h
  exact h

/-- Fréchet differentiation along a differentiable projected trajectory gives
exactly the Eq. (3) integrand under the `B(A)` sign convention. -/
theorem hasDerivAt_potential_along_trajectory
    (A : ℝ × ℝ → ℝ) (dA : ℝ × ℝ →L[ℝ] ℝ)
    (gamma : ℝ → ℝ × ℝ) (vx vy : ℝ → ℝ) (t : ℝ)
    (fieldDifferentiable : HasFDerivAt A dA (gamma t))
    (pathDifferentiable : HasDerivAt gamma (vx t, vy t) t) :
    HasDerivAt (fun s => A (gamma s))
      (trajectoryIntegrand (fun s => partialY A (gamma s))
        (fun s => -partialX A (gamma s)) vx vy t) t := by
  have h := fieldDifferentiable.comp_hasDerivAt t pathDifferentiable
  convert h using 1
  have hdirection : (vx t, vy t) = vx t • (1, 0) + vy t • (0, 1) := by
    ext <;> simp
  rw [hdirection, map_add, map_smul, map_smul]
  have hx : dA (1, 0) = partialX A (gamma t) := by
    rw [partialX, fieldDifferentiable.fderiv]
  have hy : dA (0, 1) = partialY A (gamma t) := by
    rw [partialY, fieldDifferentiable.fderiv]
  rw [hx, hy]
  simp only [smul_eq_mul]
  unfold trajectoryIntegrand
  ring

/-- Eq. (3): exact potential change along a curved constant- or sliding-HT
trajectory.  The HT velocity enters only through the supplied path derivative;
no window, interpolation, or quadrature convention is inferred. -/
theorem curvedHT_potential_integral
    (A : ℝ × ℝ → ℝ) (dA : ℝ → ℝ × ℝ →L[ℝ] ℝ)
    (gamma : ℝ → ℝ × ℝ) (vx vy : ℝ → ℝ) (t0 t1 : ℝ)
    (fieldDifferentiable : ∀ t ∈ uIcc t0 t1, HasFDerivAt A (dA t) (gamma t))
    (pathDifferentiable : ∀ t ∈ uIcc t0 t1, HasDerivAt gamma (vx t, vy t) t)
    (integrable : IntervalIntegrable
      (trajectoryIntegrand (fun s => partialY A (gamma s))
        (fun s => -partialX A (gamma s)) vx vy) volume t0 t1) :
    A (gamma t1) - A (gamma t0) =
      ∫ t in t0..t1,
        trajectoryIntegrand (fun s => partialY A (gamma s))
          (fun s => -partialX A (gamma s)) vx vy t := by
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ integrable
  intro t ht
  exact hasDerivAt_potential_along_trajectory A (dA t) gamma vx vy t
    (fieldDifferentiable t ht) (pathDifferentiable t ht)

/-- Composition of Eq. (2) with the normal and tangential initial-field laws
produces the three spatial Cauchy data on `y = 0`.  It proves no extension
away from that line and treats plus/minus-`y` marching as a separate problem. -/
theorem spatialCauchy_initialData
    (fullA : ℝ × ℝ → ℝ) (a bx0 bY0 : ℝ → ℝ) (x : ℝ)
    (restriction : ∀ ξ, fullA (ξ, 0) = a ξ)
    (normalField : ∀ ξ, partialY fullA (ξ, 0) = bx0 ξ)
    (tangentialField : ∀ ξ, partialX fullA (ξ, 0) = -bY0 ξ)
    (derivativeLaw : ∀ ξ ∈ uIcc 0 x, HasDerivAt a (-bY0 ξ) ξ)
    (integrable : IntervalIntegrable bY0 volume 0 x)
    (normalization : a 0 = 0) :
    fullA (x, 0) = -∫ ξ in 0..x, bY0 ξ ∧
      partialY fullA (x, 0) = bx0 x ∧
      partialX fullA (x, 0) = -bY0 x := by
  exact ⟨by rw [restriction, constantHT_potential_integral_zero a bY0 x
      derivativeLaw integrable normalization], normalField x, tangentialField x⟩

/-- The straight path `t ↦ (t, 0)` and potential `A(x,y)=x` provide a
nonvacuous curved-integral witness.  This is only an integration identity. -/
theorem trajectory_integral_nonvacuity :
    (1 : ℝ) - 0 = ∫ t in (0 : ℝ)..1,
      trajectoryIntegrand (fun _ => 0) (fun _ => -1) (fun _ => 1) (fun _ => 0) t := by
  norm_num [trajectoryIntegrand]

end GeoLean.Physics.GradShafranovTrajectory

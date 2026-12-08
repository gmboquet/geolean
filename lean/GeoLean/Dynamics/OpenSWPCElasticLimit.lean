import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Elastic limit of the OpenSWPC generalized Zener stress law

Maeda et al. (2017), physical PDF page 3, Eq. (5), gives the normal and
off-diagonal stress rates of the generalized Zener body. This file is an
algebraic specialization of the *printed constitutive law*: all Zener excess
relaxation ratios and memory-variable sums are set to zero. It does not
derive elasticity from conservation laws, prove the memory ODE (Eq. 6), or
represent the finite-Q author-code example. `lambdaR` and `muR` are relaxed
Lamé moduli. `divergence` and `directionalGradient` are the printed spatial
velocity derivatives, supplied by the field model.

In a one-dimensional longitudinal homogeneous medium, the specialized
normal law has modulus lambdaR + 2*muR. Dividing by positive density gives
the usual squared P-wave speed; proving a wave PDE additionally requires
momentum Eq. (1), derivative commutation, and regularity premises.
-/

namespace GeoLean.Dynamics.OpenSWPCElasticLimit

noncomputable def normalStressRate
    (lambdaR muR tauP tauS divergence directionalGradient memorySum : ℝ) : ℝ :=
  ((lambdaR + 2 * muR) * (1 + tauP) - 2 * muR * (1 + tauS)) * divergence +
  2 * muR * (1 + tauS) * directionalGradient + memorySum

noncomputable def shearStressRate
    (muR tauS gradientIJ gradientJI memorySum : ℝ) : ℝ :=
  muR * (1 + tauS) * (gradientIJ + gradientJI) + memorySum

/-- Printed normal Eq. (5) reduces to the Lamé stress rate only after the
declared no-memory, no-excess-relaxation material specialization. -/
theorem normal_elastic_limit
    (lambdaR muR divergence directionalGradient : ℝ) :
    normalStressRate lambdaR muR 0 0 divergence directionalGradient 0 =
      lambdaR * divergence + 2 * muR * directionalGradient := by
  unfold normalStressRate
  ring

/-- The same declared specialization of the off-diagonal part of Eq. (5). -/
theorem shear_elastic_limit (muR gradientIJ gradientJI : ℝ) :
    shearStressRate muR 0 gradientIJ gradientJI 0 =
      muR * (gradientIJ + gradientJI) := by
  unfold shearStressRate
  ring

/-- A longitudinal one-dimensional velocity field has the same divergence
and selected diagonal gradient. The resulting normal-stress rate has the
P-wave modulus of a homogeneous isotropic elastic material. -/
theorem longitudinal_elastic_modulus (lambdaR muR gradient : ℝ) :
    normalStressRate lambdaR muR 0 0 gradient gradient 0 =
      (lambdaR + 2 * muR) * gradient := by
  rw [normal_elastic_limit]
  ring

noncomputable def longitudinalSpeedSquared (rho lambdaR muR : ℝ) : ℝ :=
  (lambdaR + 2 * muR) / rho

theorem positive_longitudinal_speed_squared
    (rho lambdaR muR : ℝ) (densityPositive : 0 < rho)
    (lambdaNonnegative : 0 ≤ lambdaR) (muPositive : 0 < muR) :
    0 < longitudinalSpeedSquared rho lambdaR muR := by
  unfold longitudinalSpeedSquared
  apply div_pos
  · linarith
  · exact densityPositive

theorem density_times_speed_squared_is_modulus
    (rho lambdaR muR : ℝ) (densityNonzero : rho ≠ 0) :
    rho * longitudinalSpeedSquared rho lambdaR muR =
      lambdaR + 2 * muR := by
  unfold longitudinalSpeedSquared
  field_simp

#print axioms normal_elastic_limit
#print axioms shear_elastic_limit
#print axioms longitudinal_elastic_modulus
#print axioms positive_longitudinal_speed_squared
#print axioms density_times_speed_squared_is_modulus

end GeoLean.Dynamics.OpenSWPCElasticLimit

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! # Directional stiffness from linear momentum balance for a traveling elastic mode -/

namespace GeoLean.Statistics.XiaoLearningDerivations

/-- Right-going plane mode in a homogeneous whole-space medium, sampled at
an interior event. With velocity profile V(t−s x), the strain perturbation
is −s V(t−s x), as obtained from a traveling displacement. Initial velocity
and strain are the same expressions at t=0. There is no reflected mode.
Stress equals the directional stiffness times strain. -/
structure PlaneMode (rho stiffness slowness : ℝ) where
  profile : ℝ → ℝ
  time : ℝ
  position : ℝ
  slope : ℝ
  differentiableAtPhase : HasDerivAt profile slope (time - slowness * position)
  varying : slope ≠ 0
  momentum : rho * deriv (fun t => profile (t - slowness * position)) time =
    deriv (fun x => (-stiffness * slowness) * profile (time - slowness * x)) position

/-- Local momentum balance and the constitutive law determine the modulus
from slowness at an event with nonconstant velocity profile. -/
theorem stiffness_of_plane_mode {rho stiffness slowness : ℝ}
    (wave : PlaneMode rho stiffness slowness) (speed : 0 < slowness) :
    rho / slowness^2 = stiffness := by
  have timeDerivative := (wave.differentiableAtPhase.comp_sub_const
    wave.time (slowness * wave.position)).deriv
  have spatialPhase : HasDerivAt (fun x : ℝ => wave.time - slowness * x)
      (-slowness) wave.position := by
    simpa using ((hasDerivAt_id' wave.position).const_mul slowness).const_sub wave.time
  have spatialProfile : HasDerivAt
      (fun x : ℝ => wave.profile (wave.time - slowness * x))
      (wave.slope * (-slowness)) wave.position :=
    wave.differentiableAtPhase.comp wave.position spatialPhase
  have traction := (spatialProfile.const_mul (-stiffness * slowness)).deriv
  have balance := wave.momentum
  rw [timeDerivative, traction] at balance
  have scaled : rho * wave.slope = (stiffness * slowness^2) * wave.slope := by
    rw [balance]
    ring
  exact (div_eq_iff (pow_ne_zero _ speed.ne')).mpr (mul_right_cancel₀ wave.varying scaled)

#print axioms stiffness_of_plane_mode

end GeoLean.Statistics.XiaoLearningDerivations

namespace GeoLean.Physics.ElasticPlaneMode

export GeoLean.Statistics.XiaoLearningDerivations (PlaneMode stiffness_of_plane_mode)

end GeoLean.Physics.ElasticPlaneMode

namespace GeoLean.Physics.ElasticPlaneMode.Propagation

alias stiffness_of_plane_mode :=
  GeoLean.Statistics.XiaoLearningDerivations.stiffness_of_plane_mode

end GeoLean.Physics.ElasticPlaneMode.Propagation

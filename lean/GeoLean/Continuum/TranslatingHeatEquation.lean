import GeoLean.Physics.FourierHeatFlux
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! # Conservation of sensible heat in translating coordinates -/

noncomputable section

namespace GeoLean.Geochemistry.XiaoHeavyOilHeat

def moving (T : Field) (front : ℝ → ℝ) : Field :=
  fun p => T (p.1 + front p.2, p.2)

/-- For ξ=x−s(t), spatial differentiation commutes with translation. -/
theorem moving_gradient (T : Field) (front : ℝ → ℝ) (ξ t : ℝ) :
    gradient (moving T front) ξ t = gradient T (ξ + front t) t :=
  deriv_comp_add_const (fun y => T (y,t)) (front t) ξ

/-- Local energy conservation ∂ₜ(cT)+∂ₓJ=0, the Fourier/advective flux
law and the chain rule give Eqs. (6.13) and (6.18). Capacity c is positive
and constant, κ is constant, s'(t)=U, and u is the material velocity.
The Fréchet derivative supplies the partial derivatives at this point. -/
theorem moving_heat_equation (T : Field) (front : ℝ → ℝ)
    (capacity conductivity velocity U ξ t : ℝ) (cpos : 0 < capacity)
    (hfront : HasDerivAt front U t)
    (dT : ℝ × ℝ →L[ℝ] ℝ) (smooth : HasFDerivAt T dT (ξ + front t,t))
    (curvature : DifferentiableAt ℝ (fun y => gradient T y t) (ξ + front t))
    (conserved : deriv (fun τ => capacity * T (ξ + front t, τ)) t +
      deriv (fun y => heatFlux T capacity velocity conductivity y t) (ξ + front t) = 0) :
    deriv (fun τ => moving T front (ξ,τ)) t =
      conductivity / capacity * deriv (fun y => gradient (moving T front) y t) ξ +
      (U - velocity) * gradient (moving T front) ξ t := by
  let x := ξ + front t
  have horizontal : HasDerivAt (fun y => T (y,t)) (dT (1,0)) x :=
    smooth.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))
  have vertical : HasDerivAt (fun τ => T (x,τ)) (dT (0,1)) t :=
    smooth.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  have ray : HasDerivAt (fun τ => moving T front (ξ,τ)) (dT (U,1)) t :=
    HasFDerivAt.comp_hasDerivAt (f := fun τ => (ξ + front τ,τ)) t smooth ((hfront.const_add ξ).prodMk (hasDerivAt_id t))
  have flux := ((horizontal.const_mul (capacity * velocity)).sub
    (curvature.hasDerivAt.const_mul conductivity)).deriv
  change deriv (fun y => heatFlux T capacity velocity conductivity y t) x =
    capacity * velocity * dT (1,0) -
      conductivity * deriv (fun y => gradient T y t) x at flux
  have energy := (vertical.const_mul capacity).deriv
  change deriv (fun τ => capacity * T (x,τ)) t +
    deriv (fun y => heatFlux T capacity velocity conductivity y t) x = 0 at conserved
  rw [energy, flux] at conserved
  have move2 : deriv (fun y => gradient (moving T front) y t) ξ =
      deriv (fun y => gradient T y t) x := by
    simp_rw [moving_gradient]
    exact deriv_comp_add_const (fun y => gradient T y t) (front t) ξ
  have direction : ((U,1) : ℝ × ℝ) = U • (1,0) + (0,1) := by ext <;> simp
  have gradEq : gradient T (ξ + front t) t = dT (1,0) := horizontal.deriv
  rw [ray.deriv, direction, map_add, map_smul, move2, moving_gradient, gradEq]
  simp only [smul_eq_mul]
  field_simp [ne_of_gt cpos]
  linarith only [conserved]

#print axioms moving_gradient
#print axioms moving_heat_equation

end GeoLean.Geochemistry.XiaoHeavyOilHeat

namespace GeoLean.Continuum.TranslatingHeatEquation

export GeoLean.Geochemistry.XiaoHeavyOilHeat (moving moving_gradient moving_heat_equation)

end GeoLean.Continuum.TranslatingHeatEquation

namespace GeoLean.Continuum.TranslatingHeatEquation.MovingFrame

alias moving_gradient :=
  GeoLean.Geochemistry.XiaoHeavyOilHeat.moving_gradient
alias moving_heat_equation :=
  GeoLean.Geochemistry.XiaoHeavyOilHeat.moving_heat_equation

end GeoLean.Continuum.TranslatingHeatEquation.MovingFrame

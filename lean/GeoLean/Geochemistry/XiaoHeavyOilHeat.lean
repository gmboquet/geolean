import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic

/-!
# Chapter 6, heat transfer ahead of a steam chamber

This is the constant-property one-dimensional specialization of §6.2.2
(pp. 325–326). The orientation is positive from the heated surface into
the cold oil. The total sensible heat flux is advective plus conductive,
the latter given by Fourier's law. Horizontal cross section is constant
and there are no distributed heat sources. The calculation is local in the
interior and the initial/boundary traces have their own domains.
-/

noncomputable section

namespace GeoLean.Geochemistry.XiaoHeavyOilHeat

open MeasureTheory Set

abbrev Field := ℝ × ℝ → ℝ

def gradient (T : Field) (x t : ℝ) : ℝ := deriv (fun y => T (y,t)) x

def heatFlux (T : Field) (capacity velocity conductivity x t : ℝ) : ℝ :=
  capacity * velocity * T (x,t) - conductivity * gradient T x t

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

/-- Exact transformation of the source's initial and boundary data in
(6.13) to the physical interval s(t)<x<L. The boundary data start at t>0,
so the hot/cold corner need not have two pointwise values. -/
theorem moving_traces (T : Field) (front : ℝ → ℝ) (L steam reservoir : ℝ)
    (frontZero : front 0 = 0)
    (initial : ∀ x ∈ Ioo 0 L, T (x,0) = reservoir)
    (left : ∀ t > 0, front t < L → T (front t,t) = steam)
    (right : ∀ t > 0, front t < L → T (L,t) = reservoir) :
    (∀ ξ ∈ Ioo 0 L, moving T front (ξ,0) = reservoir) ∧
    (∀ t > 0, front t < L →
      moving T front (0,t) = steam ∧ moving T front (L-front t,t) = reservoir) := by
  constructor
  · simpa [moving, frontZero] using initial
  · intro t ht hfront
    simpa [moving] using And.intro (left t ht hfront) (right t ht hfront)

/-- Definition of the complementary error function as a normalized Gaussian tail. -/
def erfc (z : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * ∫ y in Ioi z, Real.exp (-(y^2))

theorem erfc_pos (z : ℝ) : 0 < erfc z := by
  have gaussian : Integrable (fun y : ℝ => Real.exp (-(y^2))) := by
    simpa using integrable_exp_neg_mul_sq (b := (1 : ℝ)) (by norm_num)
  letI : NeZero (volume (Ioi z)) := ⟨by simp [Real.volume_Ioi]⟩
  exact mul_pos (div_pos (by norm_num) (Real.sqrt_pos.2 Real.pi_pos))
    (integral_exp_pos (gaussian.integrableOn (s := Ioi z)))

/-- The normalized temperature given by Eq. (6.21), printed p. 326. -/
def printedTemperature (ξ τ : ℝ) : ℝ :=
  (erfc ((ξ+τ)/(2*Real.sqrt τ)) +
   Real.exp (-ξ) * erfc ((ξ-τ)/(2*Real.sqrt τ))) / 2

/-- The erfc profile in (6.21) is strictly positive at every finite
right endpoint and positive time. Hence it cannot satisfy the homogeneous
finite right Dirichlet value in (6.20), even if evaluated at the correctly
translated endpoint. A boundary at infinity is a different domain. -/
theorem printed_solution_misses_finite_boundary (right : ℝ) :
    ∀ τ ∈ Ioi (0 : ℝ), 0 < printedTemperature right τ := by
  intro τ _
  unfold printedTemperature
  exact div_pos (add_pos (erfc_pos _) (mul_pos (Real.exp_pos _) (erfc_pos _))) (by norm_num)

#print axioms moving_gradient
#print axioms moving_heat_equation
#print axioms moving_traces
#print axioms erfc_pos
#print axioms printed_solution_misses_finite_boundary

end GeoLean.Geochemistry.XiaoHeavyOilHeat

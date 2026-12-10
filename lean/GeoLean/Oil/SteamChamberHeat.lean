import GeoLean.Continuum.TranslatingHeatEquation
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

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

#print axioms moving_traces
#print axioms erfc_pos
#print axioms printed_solution_misses_finite_boundary

end GeoLean.Geochemistry.XiaoHeavyOilHeat

namespace GeoLean.Geochemistry.XiaoTransportChecks

/-- In a thermal recovery cell, the transfer from the steam to the rock
is internal. The combined inventory changes by net externally delivered
energy, independently of the common heat-exchange coefficient. -/
theorem steam_exchange_energy_budget (steam rock delivered exhausted lost exchanged : ℝ) :
    (steam + delivered - exhausted - exchanged) + (rock + exchanged - lost) =
      steam + rock + delivered - exhausted - lost := by ring

end GeoLean.Geochemistry.XiaoTransportChecks

namespace GeoLean.Geochemistry.XiaoTransportChapters

/-- Ch. 6, Eqs. (6.13)–(6.18), pp. 325–326. The physical right boundary is
fixed at x=L. If s is the accumulated displacement in (6.14), the moving
coordinate of that boundary is L-s, and imposing data there reproduces the
physical boundary value. At s>0, the point ξ=L lies outside the interval. -/
theorem sagd_fixed_boundary_pullback (temperature : ℝ → ℝ) (L s reservoir : ℝ)
    (advancing : 0 < s) (inside : s < L) (far : temperature L = reservoir) :
    let moving := fun ξ => temperature (ξ+s)
    moving (L-s) = reservoir ∧ 0 < L-s ∧ L-s < L ∧ L < L+s := by
  dsimp
  rw [sub_add_cancel]
  exact ⟨far, sub_pos.mpr inside, by linarith, by linarith⟩

/-- At t=0 the initial condition and hot boundary in (6.13) cannot both be
imposed pointwise at their common corner for distinct temperatures. A model
can prescribe the boundary for t>0 and the initial data on the interior. -/
theorem sagd_incompatible_closed_corner (T : ℝ → ℝ → ℝ) (left steam reservoir : ℝ)
    (hot : reservoir < steam) (initial : ∀ x, T x 0 = reservoir) :
    T left 0 ≠ steam := by rw [initial]; exact ne_of_lt hot

#print axioms sagd_fixed_boundary_pullback
#print axioms sagd_incompatible_closed_corner

end GeoLean.Geochemistry.XiaoTransportChapters

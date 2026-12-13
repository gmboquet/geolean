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

namespace GeoLean.Oil.SteamChamberHeat

/-- Chapter 6, Eq. (6.20), fixed unit interval benchmark. With Δt = h²/4,
the centered conservative face flux for Tₜ = ∂ₓ(Tₓ + T) gives exactly this
three-point recurrence. The weights are nonnegative for h ≤ 2. -/
theorem centered_heat_flux (l m r h : ℝ) (pos : 0 < h) :
    m + h / 4 * (((r - m) / h + (m + r) / 2) -
      ((m - l) / h + (l + m) / 2)) =
      (1 / 4 - h / 8) * l + m / 2 + (1 / 4 + h / 8) * r := by
  field_simp
  ring

/-- A posteriori maximum-norm bound for every step on a finite interval.
Here e is the signed difference of two trajectories. The residual is the
difference of their one-step defects. The boundary tolerance also covers
the two initial corners. No regularity of the initial trace is needed.
Taking both tolerances zero gives uniqueness on this mesh. -/
theorem centered_heat_error (e : ℕ → ℕ → ℝ) (cells steps : ℕ) (h ε δ : ℝ)
    (grid : 0 < h) (stable : h ≤ 2) (defect : 0 ≤ δ)
    (initial : ∀ i ≤ cells, |e 0 i| ≤ ε)
    (left : ∀ t ≤ steps, |e t 0| ≤ ε)
    (right : ∀ t ≤ steps, |e t cells| ≤ ε)
    (interior : ∀ t < steps, ∀ i, 0 < i → i < cells →
      |e (t+1) i - ((1/4-h/8)*e t (i-1) + e t i / 2 + (1/4+h/8)*e t (i+1))| ≤ δ) :
    ∀ t ≤ steps, ∀ i ≤ cells, |e t i| ≤ ε + t * δ := by
  intro t
  induction t with
  | zero => simpa using (fun (_ : 0 ≤ steps) => initial)
  | succ t ih =>
    intro ht i hi
    have grow : ε ≤ ε + (↑(t+1 : ℕ) : ℝ) * δ :=
      le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) defect)
    by_cases il : i = 0
    · subst i
      exact (left _ ht).trans grow
    by_cases ir : i = cells
    · subst i
      exact (right _ ht).trans grow
    have prev := ih (by omega)
    have a : (0 : ℝ) ≤ 1/4-h/8 := by linarith
    have b : (0 : ℝ) ≤ 1/4+h/8 := by linarith
    have l := mul_le_mul_of_nonneg_left (prev (i-1) (by omega)) a
    have r := mul_le_mul_of_nonneg_left (prev (i+1) (by omega)) b
    have m := prev i hi
    have step := interior t ht i (by omega) (by omega)
    have L := abs_le.mp (show |(1/4-h/8)*e t (i-1)| ≤ _ from by
      rw [abs_mul, abs_of_nonneg a])
    have R := abs_le.mp (show |(1/4+h/8)*e t (i+1)| ≤ _ from by
      rw [abs_mul, abs_of_nonneg b])
    rcases abs_le.mp step with ⟨s₁, s₂⟩
    rcases abs_le.mp m with ⟨m₁, m₂⟩
    rw [Nat.cast_succ]
    apply abs_le.mpr
    constructor <;> linarith only [l, r, L.1, L.2, R.1, R.2, m₁, m₂, s₁, s₂]

#print axioms centered_heat_flux
#print axioms centered_heat_error

end GeoLean.Oil.SteamChamberHeat

namespace GeoLean.Oil.SteamChamberHeat

/-- Table 6.2 and Fig. 6.5. At a common volume basis, a material balance
with nonnegative remaining oil and no external oil input implies a minimum
number of block equivalents. Each dimension, porosity and saturation is
allowed its half-last-digit upper value. -/
theorem recovery_requires_volume (blocks initial remaining produced : ℚ)
    (balance : initial = remaining + produced)
    (stock : 0 ≤ remaining)
    (capacity : initial ≤ blocks * (20.5 * 50.5 * 500.5 * 0.255 * 0.805))
    (reported : 2450000 * 0.15898725 ≤ produced) :
    3.66 < blocks := by
  linarith

/-- Enthalpy in kJ/kg at 2 MPa. The largest quality consistent with
rounding 0.7 to tenths still gives a lower enthalpy than the 250 °C
single-phase table value. Table values include rounding allowances. -/
theorem wet_steam_enthalpy_gap (liquid vapor hot quality : ℚ)
    (liquidUpper : liquid ≤ 908.505) (vaporUpper : vapor ≤ 2798.35)
    (hotLower : 2903.15 ≤ hot) (q : 0 ≤ quality) (qu : quality ≤ 0.75) :
    577.26125 ≤ hot - ((1-quality)*liquid + quality*vapor) := by
  linarith [mul_le_mul_of_nonneg_left liquidUpper (by linarith : 0 ≤ 1-quality),
    mul_le_mul_of_nonneg_left vaporUpper q]

end GeoLean.Oil.SteamChamberHeat

namespace GeoLean.Oil.SteamChamberHeat

export GeoLean.Geochemistry.XiaoHeavyOilHeat
  (erfc printedTemperature)
alias moving_traces :=
  GeoLean.Geochemistry.XiaoHeavyOilHeat.moving_traces
alias erfc_pos :=
  GeoLean.Geochemistry.XiaoHeavyOilHeat.erfc_pos
alias printed_solution_misses_finite_boundary :=
  GeoLean.Geochemistry.XiaoHeavyOilHeat.printed_solution_misses_finite_boundary

alias steam_exchange_energy_budget :=
  GeoLean.Geochemistry.XiaoTransportChecks.steam_exchange_energy_budget

alias sagd_fixed_boundary_pullback :=
  GeoLean.Geochemistry.XiaoTransportChapters.sagd_fixed_boundary_pullback
alias sagd_incompatible_closed_corner :=
  GeoLean.Geochemistry.XiaoTransportChapters.sagd_incompatible_closed_corner

end GeoLean.Oil.SteamChamberHeat

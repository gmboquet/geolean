import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! # Spatial averaging of Monod and bimolecular rates -/

namespace GeoLean.Geochemistry.XiaoTransportChecks

/-- For two equal-volume cells, the unresolved covariance gives the
exact gap between averaging local bimolecular rates and using the
product of the spatial means. -/
theorem two_cell_bimolecular_mean_defect (rate a₁ a₂ b₁ b₂ : ℝ) :
    (rate * a₁ * b₁ + rate * a₂ * b₂) / 2 -
        rate * ((a₁ + a₂) / 2) * ((b₁ + b₂) / 2) =
      rate * (a₁ - a₂) * (b₁ - b₂) / 4 := by ring

end GeoLean.Geochemistry.XiaoTransportChecks

namespace GeoLean.Geochemistry.XiaoReservoirInitialData

/-- Tartakovsky, ch. 11, Eqs. (11.13)–(11.18), Figs. 11.2–11.4. A slab of
the inlet is fed on two disjoint supports. Fraction f of the inlet carries A
and 1-f carries B. A coarse uniformly mixed cell initialized by those same
mean concentrations can produce product before either pure stream can.
Rate is the local, instantaneous normalized bimolecular rate. -/
theorem segregated_inlet_rate_defect (a b k f : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hf : 0 < f) (hF : f < 1) :
    let coarse := k * (f*a) * ((1-f)*b)
    let localMean := f * (k*a*0) + (1-f) * (k*0*b)
    coarse - localMean = k * a * b * f * (1-f) ∧ 0 < coarse - localMean := by
  dsimp
  constructor
  · ring
  · simp only [mul_zero, zero_mul, add_zero, sub_zero]
    exact mul_pos (mul_pos hk (mul_pos hf ha)) (mul_pos (sub_pos.mpr hF) hb)

#print axioms segregated_inlet_rate_defect

end GeoLean.Geochemistry.XiaoReservoirInitialData

namespace GeoLean.Geochemistry.XiaoTransportChapters

/-- Chapter 10, §10.3.1 and §10.5. Two equal-volume subcells, same maximum
and half-saturation parameter. Cross-multiplying the local and mean-field
Monod laws yields an exact positive bias proportional to squared heterogeneity. -/
theorem monod_upscaling_defect (v k x y : ℝ) (hv : 0 < v) (hk : 0 < k)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (heterogeneous : x ≠ y) :
    let coarse := v*(x+y)/(2*k+x+y)
    let exactMean := (v*x/(k+x) + v*y/(k+y))/2
    coarse - exactMean = v*k*(x-y)^2 / (2*(2*k+x+y)*(k+x)*(k+y)) ∧
      exactMean < coarse := by
  dsimp
  have sumPos : 0 < 2*k+x+y := by linarith
  have xPos := add_pos_of_pos_of_nonneg hk hx
  have yPos := add_pos_of_pos_of_nonneg hk hy
  have identity :
      v*(x+y)/(2*k+x+y) - (v*x/(k+x) + v*y/(k+y))/2 =
        v*k*(x-y)^2 / (2*(2*k+x+y)*(k+x)*(k+y)) := by
    field_simp [ne_of_gt sumPos, ne_of_gt xPos, ne_of_gt yPos]
    ring
  refine ⟨identity, sub_pos.mp ?_⟩
  rw [identity]
  exact div_pos (mul_pos (mul_pos hv hk) (sq_pos_of_ne_zero (sub_ne_zero.mpr heterogeneous)))
    (by positivity)

#print axioms monod_upscaling_defect

end GeoLean.Geochemistry.XiaoTransportChapters

namespace GeoLean.Geochemistry.ReactiveTransport.ReactionUpscaling

variable {I : Type*} [Fintype I]

/-- Chapter 10, §§10.3 and 10.5. For arbitrary pore-volume weights,
the exact bias of the mean-field Monod closure is a sum of nonnegative
local corrections. The linear tangent terms cancel by the definition
of the mean. Zero-weight cells may have any nonnegative concentration. -/
theorem weighted_monod_bias (w x : I → ℝ) (v k μ : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i)
    (norm : ∑ i, w i = 1) (mean : ∑ i, w i * x i = μ)
    (hv : 0 ≤ v) (hk : 0 < k) :
    let uptake := fun y => v*y/(k+y)
    let gap := uptake μ - ∑ i, w i * uptake (x i)
    gap = ∑ i, w i * (v*k*(x i-μ)^2/((k+μ)^2*(k+x i))) ∧ 0 ≤ gap := by
  have hμ : 0 ≤ μ := mean ▸ Finset.sum_nonneg (s := Finset.univ)
    (f := fun i => w i * x i) (fun i _ => mul_nonneg (hw i) (hx i))
  let slope := v*k/(k+μ)^2
  have tangent (i : I) :
      w i * (v*k*(x i-μ)^2/((k+μ)^2*(k+x i))) =
      w i * (v*μ/(k+μ)) - w i * (v*x i/(k+x i)) +
        (w i*x i - w i*μ)*slope := by
    dsimp [slope]
    have hp := add_pos_of_pos_of_nonneg hk (hx i)
    have hq := add_pos_of_pos_of_nonneg hk hμ
    field_simp
    ring
  dsimp only
  suffices eq : v*μ/(k+μ) - ∑ i, w i * (v*x i/(k+x i)) =
      ∑ i, w i * (v*k*(x i-μ)^2/((k+μ)^2*(k+x i))) by
    refine ⟨eq, ?_⟩
    rw [eq]
    apply Finset.sum_nonneg
    intro i _
    have := hw i
    have := hx i
    positivity
  simp_rw [tangent]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, mean, norm]
  ring

/-- Chapter 11, Eqs. (11.40)–(11.43). For centered particle displacement
x and centered increment d, the observed difference of population variances
equals the increment variance plus twice their cross moment. Ignoring the
cross term requires an additional decorrelation assumption. -/
theorem displacement_variance_step (x d : I → ℝ) (n : ℝ) :
    (∑ i, (x i + d i)^2) / n - (∑ i, (x i)^2) / n =
      (∑ i, (d i)^2) / n + 2 * (∑ i, x i * d i) / n := by
  have localId (i : I) : (x i + d i)^2 = (x i)^2 + (d i)^2 + 2*(x i*d i) := by ring
  simp_rw [localId, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Chapter 11, Eqs. (11.44)–(11.46). For a normalized quadrature rule
and arbitrary particle correlations, use the weighted cross moment to
recover the exact local mean rate from the two coarse concentrations.
No independence of the particles or the reactants is assumed. -/
theorem weighted_bimolecular_closure (w a b : I → ℝ) (k A B : ℝ)
    (norm : ∑ i, w i = 1) (meanA : ∑ i, w i * a i = A)
    (meanB : ∑ i, w i * b i = B) :
    (∑ i, w i * (k*a i*b i)) =
      k * (A*B + ∑ i, w i * ((a i-A)*(b i-B))) := by
  have localId (i : I) : w i * ((a i-A)*(b i-B)) =
      w i*(a i*b i) - w i*a i*B - w i*b i*A + w i*(A*B) := by ring
  have rate (i : I) : w i * (k*a i*b i) = k * (w i*(a i*b i)) := by ring
  simp_rw [localId, rate, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, meanA, meanB, norm]
  ring

#print axioms weighted_monod_bias
#print axioms displacement_variance_step
#print axioms weighted_bimolecular_closure

end GeoLean.Geochemistry.ReactiveTransport.ReactionUpscaling

/-! Particle exchange and a linear stochastic limit for effective reactive transport. -/
namespace GeoLean.Geochemistry.ReactiveTransport.ReactionUpscaling

open Finset Filter

variable {ι : Type*} [Fintype ι]

/-- Diffusive contribution to mᵢ dAᵢ/dt on a closed particle graph.
The coefficient includes −D_eff times the radial kernel derivative factor. -/
def exchange (K : ι → ι → ℝ) (u : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, K i j * (u j - u i)

theorem closed_exchange (K : ι → ι → ℝ) (u : ι → ℝ)
    (symm : ∀ i j, K i j = K j i) :
    ∑ i, exchange K u i = 0 := by
  unfold exchange
  have h : ∑ i, ∑ j, K i j * (u j - u i) = -(∑ i, ∑ j, K i j * (u j - u i)) := by
    nth_rw 1 [sum_comm]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    rw [symm j i]
    ring
  linarith

theorem dissipation (K : ι → ι → ℝ) (u : ι → ℝ)
    (symm : ∀ i j, K i j = K j i) (pos : ∀ i j, 0 ≤ K i j) :
    ∑ i, u i * exchange K u i ≤ 0 := by
  simp only [exchange, mul_sum]
  have h : (∑ i, ∑ j, u i * (K i j * (u j - u i))) +
      (∑ i, ∑ j, u j * (K j i * (u i - u j))) ≤ 0 := by
    rw [← sum_add_distrib]
    apply sum_nonpos
    intro i _
    rw [← sum_add_distrib]
    apply sum_nonpos
    intro j _
    rw [symm j i]
    nlinarith [mul_nonneg (pos i j) (sq_nonneg (u i - u j))]
  rw [sum_comm (f := fun i j => u j * (K j i * (u i - u j)))] at h
  linarith

/-- Either reagent and C form a conserved equivalent inventory. Boundary
fluxes, sources and changing particle membership must be counted separately. -/
theorem inventory (K : ι → ι → ℝ) (u c mass rate du dc : ι → ℝ)
    (symm : ∀ i j, K i j = K j i)
    (consume : ∀ i, mass i * du i = exchange K u i - rate i)
    (make : ∀ i, mass i * dc i = exchange K c i + rate i) :
    ∑ i, mass i * (du i + dc i) = 0 := by
  simp_rw [mul_add, consume, make, sub_add_add_cancel]
  rw [sum_add_distrib, closed_exchange K u symm, closed_exchange K c symm, add_zero]

/-- A purely transported gradient can widen a mean plume without molecular
mixing. For complementary normalized tracers the excess is a sum of squares. -/
theorem segregation (a w : ι → ℝ) (mean : ℝ)
    (normalized : ∑ i, w i = 1) (avg : ∑ i, w i * a i = mean) :
    mean * (1 - mean) - ∑ i, w i * (a i * (1 - a i)) =
      ∑ i, w i * (a i - mean)^2 := by
  have h : ∀ i, w i * (a i - mean)^2 =
      w i * a i * (1 - 2 * mean) + w i * mean^2 - w i * (a i * (1 - a i)) := by
    intro i
    ring
  simp_rw [h]
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, avg, normalized]
  ring

/-- For stationary velocity covariance V exp(−γ|τ|), integrate covariance
twice with zero initial displacement. The result has the Einstein slope. -/
noncomputable def spread (V γ t : ℝ) : ℝ :=
  2 * V / γ * (t - (1 - Real.exp (-γ * t)) / γ)

theorem spread_zero (V γ : ℝ) : spread V γ 0 = 0 := by
  simp [spread]

theorem spread_slope (V γ t : ℝ) (pos : 0 < γ) :
    HasDerivAt (spread V γ) (2 * V / γ * (1 - Real.exp (-γ * t))) t := by
  have e := (((hasDerivAt_id' t).const_mul (-γ)).exp)
  have h := ((hasDerivAt_id' t).sub ((e.const_sub 1).div_const γ)).const_mul (2 * V / γ)
  convert h using 1
  field_simp

theorem einstein_limit (V γ : ℝ) (pos : 0 < γ) :
    Tendsto (deriv (spread V γ)) atTop (nhds (2 * V / γ)) := by
  have h := Real.tendsto_exp_atBot.comp
    (tendsto_id.atTop_mul_const_of_neg (neg_neg_of_pos pos))
  have h' : Tendsto (fun t => Real.exp (-γ * t)) atTop (nhds 0) := by
    simpa only [Function.comp_def, id_eq, mul_comm] using h
  have lim := (tendsto_const_nhds (x := 2 * V / γ)).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub h')
  rw [show deriv (spread V γ) = fun t => 2 * V / γ * (1 - Real.exp (-γ * t))
    from funext fun t => (spread_slope V γ t pos).deriv]
  simpa using lim

/-- Conditional on additive, independent zero-mean innovations of variance
σ²dt, explicit Euler has a timestep-dependent stationary variance. -/
theorem euler_variance {γ dt V σ : ℝ} (g : 0 < γ) (h : 0 < dt) (stable : dt * γ < 2)
    (update : V = (1 - γ * dt)^2 * V + σ^2 * dt) :
    V = σ^2 / (γ * (2 - dt * γ)) := by
  have hd : 0 < 2 - dt * γ := by linarith
  rw [eq_div_iff (by positivity : γ * (2 - dt * γ) ≠ 0)]
  apply mul_left_cancel₀ h.ne'
  linarith

theorem euler_bias {γ dt σ : ℝ} (g : 0 < γ) (h : 0 < dt) (stable : dt * γ < 2)
    (forcing : 0 < σ) :
    σ^2 / (2 * γ) < σ^2 / (γ * (2 - dt * γ)) := by
  have hd : 0 < 2 - dt * γ := by linarith
  apply div_lt_div_of_pos_left (by positivity) (by positivity)
  nlinarith [mul_pos h (sq_pos_of_pos g)]

end GeoLean.Geochemistry.ReactiveTransport.ReactionUpscaling

namespace GeoLean.Geochemistry.ReactiveTransport.ReactionUpscaling

alias two_cell_bimolecular_mean_defect :=
  GeoLean.Geochemistry.XiaoTransportChecks.two_cell_bimolecular_mean_defect

alias segregated_inlet_rate_defect :=
  GeoLean.Geochemistry.XiaoReservoirInitialData.segregated_inlet_rate_defect

alias monod_upscaling_defect :=
  GeoLean.Geochemistry.XiaoTransportChapters.monod_upscaling_defect

end GeoLean.Geochemistry.ReactiveTransport.ReactionUpscaling

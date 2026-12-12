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

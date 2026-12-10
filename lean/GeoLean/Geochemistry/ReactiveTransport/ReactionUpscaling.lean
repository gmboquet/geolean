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

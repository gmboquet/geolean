import GeoLean.Geochemistry.ReactiveTransport.AqueousReactions

/-! Two-domain storage and conservative pulse transfer in vertical flow beds. -/
namespace GeoLean.Hydrogeology.WetlandTracer

/-- With effective saturations the mobile and immobile updates stay in the
physical interval, and internal exchange cancels in the total inventory. -/
theorem exchange_step {m i r a x y : ℝ}
    (ha : 0 ≤ a) (am : a ≤ m) (ai : a ≤ i)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    let d := a * (x - y)
    m * x - d ∈ Set.Icc (0 : ℝ) m ∧
    r + i * y + d ∈ Set.Icc r (r + i) ∧
    (m * x - d) + (r + i * y + d) = m * x + (r + i * y) := by
  have ax := mul_le_mul_of_nonneg_left hx.2 ha
  have ay := mul_le_mul_of_nonneg_left hy.2 ha
  have mx := mul_nonneg (sub_nonneg.mpr am) hx.1
  have iy := mul_nonneg (sub_nonneg.mpr ai) hy.1
  have mu := mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr am)
  have iu := mul_le_mul_of_nonneg_left hy.2 (sub_nonneg.mpr ai)
  dsimp
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · linarith [mul_nonneg ha hy.1]
  · linarith
  · linarith [mul_nonneg ha hx.1]
  · linarith
  · ring

/-- Dividing by full storage at the dry endpoint removes immobile
water below residual even for arbitrarily small positive steps. -/
theorem residual_endpoint {a r s : ℝ} (ha : 0 < a) (hr : 0 < r) (hs : r < s) :
    r + a * (0 - r / s) < r := by
  have h := mul_pos ha (div_pos hr (hr.trans hs))
  linarith

/-- Log of the first-passage density up to an additive constant,
in cumulative liquid outflow x. -/
noncomputable def logPulse (v p x : ℝ) := -3 / 2 * Real.log x - (x - v)^2 / (4 * p * v * x)

theorem logPulse_slope {v p x : ℝ} (hv : 0 < v) (hp : 0 < p) (hx : 0 < x) :
    HasDerivAt (logPulse v p) ((v^2 - x^2 - 6*p*v*x) / (4*p*v*x^2)) x := by
  have h := hasDerivAt_id' x
  have d := ((h.log hx.ne').const_mul (-3/2 : ℝ)).sub
    (((h.sub_const v).pow 2).div (h.const_mul (4*p*v)) (by positivity))
  convert d using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

/-- The sign change of the log derivative fixes the unique mode. -/
theorem pulse_mode {v p x : ℝ} (hv : 0 < v) (hp : 0 < p) :
    let u := v / (Real.sqrt (1 + p^2*9) + 3*p)
    0 < u ∧
    v^2 - x^2 - 6*p*v*x = (u - x) * (u + x + 6*p*v) := by
  have h := Real.sq_sqrt (show 0 ≤ 1 + p^2*9 by positivity)
  dsimp
  refine ⟨by positivity, ?_⟩
  field_simp
  linear_combination v^2 * h

/-- A nonnegative finite pulse and averaging over samples cannot raise
the predicted concentration above a common unit-mass response ceiling. -/
theorem pulse_bound {ι : Type*} (s : Finset ι) (weight response : ι → ℝ)
    {limit : ℝ} (hl : 0 ≤ limit) (hw : ∀ j ∈ s, 0 ≤ weight j)
    (mass : ∑ j ∈ s, weight j ≤ 1) (bound : ∀ j ∈ s, response j ≤ limit) :
    ∑ j ∈ s, weight j * response j ≤ limit := by
  have h := Finset.sum_le_sum (s := s) fun j hj =>
    mul_le_mul_of_nonneg_left (bound j hj) (hw j hj)
  rw [← Finset.sum_mul] at h
  exact h.trans (by simpa using mul_le_mul_of_nonneg_right mass hl)

end GeoLean.Hydrogeology.WetlandTracer

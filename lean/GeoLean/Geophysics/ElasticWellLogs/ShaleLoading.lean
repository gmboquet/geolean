import GeoLean.Geophysics.ElasticWellLogs

/-! Matched laboratory stresses, paired strain gauges and the two shear arrivals. -/

namespace GeoLean.Geophysics.ElasticWellLogs.ShaleLoading

/-- Axisymmetric incremental strain under uniaxial stress and zero lateral traction.
Stress and strain below are increments over the same loading interval. -/
theorem static_secant {lame shear axial radial stress : ℝ}
    (ha : axial ≠ 0) (stable : lame + shear ≠ 0)
    (loaded : stress = lame * (axial + 2*radial) + 2*shear*axial)
    (free : 0 = lame * (axial + 2*radial) + 2*shear*radial) :
    stress / axial = shear * (3*lame + 2*shear) / (lame + shear) ∧
      -radial / axial = lame / (2*(lame + shear)) := by
  have diff : stress = 2*shear*(axial-radial) := by linarith
  constructor
  · apply (div_eq_div_iff ha stable).mpr
    rw [diff]
    linear_combination shear * free
  · apply (div_eq_div_iff ha (mul_ne_zero (by norm_num) stable)).mpr
    linarith

/-- The two positive shear arrivals admit a common speed if and only if the
fractional tolerance reaches their separation divided by their sum. -/
theorem common_shear_speed {slow fast r : ℝ}
    (h : 0 < slow) (order : slow ≤ fast) (radius : 0 ≤ r) :
    (∃ s : ℝ, |s-slow| ≤ r*slow ∧ |s-fast| ≤ r*fast) ↔
      (fast-slow)/(fast+slow) ≤ r := by
  rw [div_le_iff₀ (by linarith : 0 < fast + slow)]
  constructor
  · rintro ⟨s,hs,hf⟩
    linarith [(abs_le.mp hs).2, (abs_le.mp hf).1]
  · intro reach
    have h₁ : 0 ≤ r*slow := mul_nonneg radius h.le
    have h₂ := mul_le_mul_of_nonneg_left order radius
    exact ⟨slow + r*slow, abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- For P and S squared speeds, the dynamic Young modulus is bounded by
rho*P. At an interior S = P/2 the upper bound is attained. -/
theorem young_cap (rho P S : ℝ) (density : 0 < rho) (stable : S < P) :
    rho*S*(3*P-4*S)/(P-S) ≤ rho*P ∧
    (rho*S*(3*P-4*S)/(P-S) = rho*P ↔ P = 2*S) := by
  have gap : rho*P - rho*S*(3*P-4*S)/(P-S) = rho*(P-2*S)^2/(P-S) := by
    field_simp [sub_ne_zero.mpr stable.ne']
    ring
  have positive := sub_pos.mpr stable
  constructor
  · apply sub_nonneg.mp
    rw [gap]
    positivity
  · constructor
    · intro eq
      rw [eq, sub_self, eq_comm, div_eq_zero_iff] at gap
      rcases gap with h | h
      · have z := (mul_eq_zero.mp h).resolve_left density.ne'
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp z)
      · exact (positive.ne' h).elim
    · intro eq
      symm
      apply sub_eq_zero.mp
      rw [gap, eq]
      simp

noncomputable def dynamicYoung (rho P S : ℝ) : ℝ := rho*S*(3*P-4*S)/(P-S)

theorem young_inc_P {rho S L H : ℝ} (density : 0 < rho) (st : S < L)
    (order : L ≤ H) : dynamicYoung rho L S ≤ dynamicYoung rho H S := by
  apply (div_le_div_iff₀ (sub_pos.mpr st) (sub_pos.mpr (lt_of_lt_of_le st order))).mpr
  have hp : 0 ≤ rho*S^2*(H-L) := by
    exact mul_nonneg (by positivity) (sub_nonneg.mpr order)
  linarith

/-- Young's modulus increases to the half-speed-squared point and then
decreases. Combined with monotonicity in P this locates all the extrema
of the velocity rectangles used for the interpolation checks. -/
theorem young_sides {rho P a b : ℝ} (d : 0 < rho) (pa : 0 < a)
    (ord : a ≤ b) (st : b < P) :
    (2*b ≤ P → dynamicYoung rho P a ≤ dynamicYoung rho P b) ∧
    (P ≤ 2*a → dynamicYoung rho P b ≤ dynamicYoung rho P a) := by
  have ha := sub_pos.mpr (lt_of_le_of_lt ord st)
  have hb := sub_pos.mpr st
  have hp : 0 ≤ P := by linarith
  have hm : 0 ≤ rho*(b-a) := mul_nonneg d.le (sub_nonneg.mpr ord)
  constructor
  · intro h
    apply (div_le_div_iff₀ ha hb).mpr
    have v : 0 ≤ 4*(P-a)*(P-b)-P^2 := by
      nlinarith [mul_le_mul (show P ≤ 2*(P-a) by linarith)
        (show P ≤ 2*(P-b) by linarith) hp (by linarith)]
    linarith [mul_nonneg hm v]
  · intro h
    apply (div_le_div_iff₀ hb ha).mpr
    have v : 0 ≤ P^2-4*(P-a)*(P-b) := by
      nlinarith [mul_le_mul (show 2*(P-a) ≤ P by linarith)
        (show 2*(P-b) ≤ P by linarith) (by linarith) hp]
    linarith [mul_nonneg hm v]


end GeoLean.Geophysics.ElasticWellLogs.ShaleLoading

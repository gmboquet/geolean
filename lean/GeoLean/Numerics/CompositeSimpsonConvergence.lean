import GeoLean.Numerics.CompositeSimpsonPolynomialError

/-!
# Composite Simpson refinement for cubic and quartic polynomials

On the uniform oriented mesh with `N > 0` panels of width `(b - a) / N`,
composite Simpson quadrature is exact for cubics. For a quartic polynomial its
signed error is exactly `c4 * (b - a)^5 / 120 * N^(-4)`. Consequently the
quartic approximation and its absolute error converge to the oriented integral
and zero respectively. These are polynomial-specific results, not a general
four-times-differentiable error or stability theorem.
-/

namespace GeoLean.Numerics.CompositeSimpsonConvergence

open Filter MeasureTheory
open scoped Interval Topology
open CompositeSimpsonPolynomialError

/-- Composite Simpson quadrature on the `N`-panel uniform oriented mesh from
`a` to `b`. The definition permits `N = 0`; the identities below assume `N > 0`. -/
noncomputable def uniformCompositeSimpson (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) : ℝ :=
  compositeSimpson f a ((b - a) / (N : ℝ)) N

/-- Cubic exactness on every positive-panel uniform mesh. -/
theorem uniformCompositeSimpson_cubic_exact (a b : ℝ) {N : ℕ} (hN : 0 < N)
    (c0 c1 c2 c3 : ℝ) :
    uniformCompositeSimpson (fun x => c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3) a b N =
      ∫ x in a..b, c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 := by
  exact compositeSimpson_cubic_exact_of_uniform_mesh a b ((b - a) / (N : ℝ)) N hN rfl
    c0 c1 c2 c3

/-- The exact signed quartic error as a constant times the inverse fourth power
of the positive panel count. -/
theorem uniformCompositeSimpson_quartic_error (a b : ℝ) {N : ℕ} (hN : 0 < N)
    (c0 c1 c2 c3 c4 : ℝ) :
    uniformCompositeSimpson
        (fun x => c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4) a b N -
      (∫ x in a..b, c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4) =
      c4 * (b - a) ^ 5 / 120 * ((N : ℝ)⁻¹) ^ 4 := by
  have hNreal : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  rw [uniformCompositeSimpson,
    compositeSimpson_quartic_error_of_uniform_mesh a b ((b - a) / (N : ℝ)) N hN rfl]
  field_simp [hNreal]

/-- The exact absolute quartic error as a nonnegative constant times the
inverse fourth power of the positive panel count. -/
theorem abs_uniformCompositeSimpson_quartic_error (a b : ℝ) {N : ℕ} (hN : 0 < N)
    (c0 c1 c2 c3 c4 : ℝ) :
    |uniformCompositeSimpson
        (fun x => c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4) a b N -
      (∫ x in a..b, c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4)| =
      |c4 * (b - a) ^ 5 / 120| * ((N : ℝ)⁻¹) ^ 4 := by
  rw [uniformCompositeSimpson_quartic_error a b hN, abs_mul, abs_pow]
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [abs_of_pos (inv_pos.mpr hNreal)]

/-- The inverse fourth power of the natural panel count tends to zero. -/
theorem tendsto_inverse_panel_count_four :
    Tendsto (fun N : ℕ => ((N : ℝ)⁻¹) ^ 4) atTop (𝓝 0) := by
  have hinv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa using hinv.pow 4

/-- Composite Simpson's signed quartic error tends to zero under uniform mesh
refinement. The eventual equality excludes the undefined zero-panel mesh. -/
theorem tendsto_uniformCompositeSimpson_quartic_error (a b : ℝ) (c0 c1 c2 c3 c4 : ℝ) :
    Tendsto (fun N : ℕ =>
      uniformCompositeSimpson
        (fun x => c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4) a b N -
      (∫ x in a..b, c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4))
      atTop (𝓝 0) := by
  have hlimit : Tendsto (fun N : ℕ =>
      c4 * (b - a) ^ 5 / 120 * ((N : ℝ)⁻¹) ^ 4) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul tendsto_inverse_panel_count_four :
      Tendsto (fun N : ℕ => c4 * (b - a) ^ 5 / 120 * ((N : ℝ)⁻¹) ^ 4)
        atTop (𝓝 (c4 * (b - a) ^ 5 / 120 * 0)))
  apply hlimit.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact (uniformCompositeSimpson_quartic_error a b hN c0 c1 c2 c3 c4).symm

/-- Uniform composite Simpson quadrature of a quartic polynomial converges to
its oriented integral. -/
theorem tendsto_uniformCompositeSimpson_quartic (a b : ℝ) (c0 c1 c2 c3 c4 : ℝ) :
    Tendsto (fun N : ℕ => uniformCompositeSimpson
      (fun x => c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4) a b N)
      atTop (𝓝 (∫ x in a..b, c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4)) := by
  have hsum := (tendsto_uniformCompositeSimpson_quartic_error a b c0 c1 c2 c3 c4).add
    (tendsto_const_nhds : Tendsto (fun _ : ℕ =>
      ∫ x in a..b, c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4) atTop
        (𝓝 (∫ x in a..b, c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4)))
  simpa using hsum

/-- Uniform composite Simpson's absolute quartic error tends to zero. -/
theorem tendsto_abs_uniformCompositeSimpson_quartic_error (a b : ℝ)
    (c0 c1 c2 c3 c4 : ℝ) :
    Tendsto (fun N : ℕ =>
      |uniformCompositeSimpson
        (fun x => c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4) a b N -
      (∫ x in a..b, c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4)|)
      atTop (𝓝 0) := by
  simpa only [Real.norm_eq_abs, norm_zero] using
    (tendsto_uniformCompositeSimpson_quartic_error a b c0 c1 c2 c3 c4).norm

/-- Cubic composite Simpson values are eventually constantly the oriented
integral, hence converge to it. -/
theorem tendsto_uniformCompositeSimpson_cubic (a b : ℝ) (c0 c1 c2 c3 : ℝ) :
    Tendsto (fun N : ℕ => uniformCompositeSimpson
      (fun x => c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3) a b N)
      atTop (𝓝 (∫ x in a..b, c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact (uniformCompositeSimpson_cubic_exact a b hN c0 c1 c2 c3).symm

#print axioms uniformCompositeSimpson
#print axioms uniformCompositeSimpson_cubic_exact
#print axioms uniformCompositeSimpson_quartic_error
#print axioms abs_uniformCompositeSimpson_quartic_error
#print axioms tendsto_inverse_panel_count_four
#print axioms tendsto_uniformCompositeSimpson_quartic_error
#print axioms tendsto_uniformCompositeSimpson_quartic
#print axioms tendsto_abs_uniformCompositeSimpson_quartic_error
#print axioms tendsto_uniformCompositeSimpson_cubic

end GeoLean.Numerics.CompositeSimpsonConvergence

import GeoLean.Numerics.CompositeTrapezoidalPolynomialError

/-!
# Composite trapezoidal refinement for affine and quadratic polynomials

On the uniform oriented mesh with `N > 0` panels of width `(b - a) / N`,
composite trapezoidal quadrature is exact for affine polynomials. For a
quadratic polynomial its signed error is exactly
`c2 * (b - a)^3 / 6 * N^(-2)`. Consequently the quadratic approximation and its
absolute error converge to the oriented integral and zero respectively. These
are polynomial-specific results, not a general twice-differentiable error or
stability theorem.
-/

namespace GeoLean.Numerics.CompositeTrapezoidalConvergence

open Filter MeasureTheory
open scoped Interval Topology
open CompositeTrapezoidalPolynomialError

/-- Composite trapezoidal quadrature on the `N`-panel uniform oriented mesh from
`a` to `b`. The definition permits `N = 0`; the identities below assume `N > 0`. -/
noncomputable def uniformCompositeTrapezoid (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) : ℝ :=
  compositeTrapezoid f a ((b - a) / (N : ℝ)) N

/-- Affine exactness on every positive-panel uniform mesh. -/
theorem uniformCompositeTrapezoid_affine_exact (a b : ℝ) {N : ℕ} (hN : 0 < N)
    (c0 c1 : ℝ) :
    uniformCompositeTrapezoid (fun x => c0 + c1 * x) a b N =
      ∫ x in a..b, c0 + c1 * x := by
  exact compositeTrapezoid_affine_exact_of_uniform_mesh a b ((b - a) / (N : ℝ)) N hN rfl
    c0 c1

/-- The exact signed quadratic error as a constant times the inverse square of
the positive panel count. -/
theorem uniformCompositeTrapezoid_quadratic_error (a b : ℝ) {N : ℕ} (hN : 0 < N)
    (c0 c1 c2 : ℝ) :
    uniformCompositeTrapezoid (fun x => c0 + c1 * x + c2 * x ^ 2) a b N -
      (∫ x in a..b, c0 + c1 * x + c2 * x ^ 2) =
      c2 * (b - a) ^ 3 / 6 * ((N : ℝ)⁻¹) ^ 2 := by
  have hNreal : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  rw [uniformCompositeTrapezoid,
    compositeTrapezoid_quadratic_error_of_uniform_mesh a b ((b - a) / (N : ℝ)) N hN rfl]
  field_simp [hNreal]

/-- The exact absolute quadratic error as a nonnegative constant times the
inverse square of the positive panel count. -/
theorem abs_uniformCompositeTrapezoid_quadratic_error (a b : ℝ) {N : ℕ} (hN : 0 < N)
    (c0 c1 c2 : ℝ) :
    |uniformCompositeTrapezoid (fun x => c0 + c1 * x + c2 * x ^ 2) a b N -
      (∫ x in a..b, c0 + c1 * x + c2 * x ^ 2)| =
      |c2 * (b - a) ^ 3 / 6| * ((N : ℝ)⁻¹) ^ 2 := by
  rw [uniformCompositeTrapezoid_quadratic_error a b hN, abs_mul, abs_pow]
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [abs_of_pos (inv_pos.mpr hNreal)]

/-- The inverse square of the natural panel count tends to zero. -/
theorem tendsto_inverse_panel_count_two :
    Tendsto (fun N : ℕ => ((N : ℝ)⁻¹) ^ 2) atTop (𝓝 0) := by
  have hinv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa using hinv.pow 2

/-- Composite trapezoidal signed quadratic error tends to zero under uniform
mesh refinement. The eventual equality excludes the undefined zero-panel mesh. -/
theorem tendsto_uniformCompositeTrapezoid_quadratic_error (a b : ℝ) (c0 c1 c2 : ℝ) :
    Tendsto (fun N : ℕ =>
      uniformCompositeTrapezoid (fun x => c0 + c1 * x + c2 * x ^ 2) a b N -
      (∫ x in a..b, c0 + c1 * x + c2 * x ^ 2)) atTop (𝓝 0) := by
  have hlimit : Tendsto (fun N : ℕ =>
      c2 * (b - a) ^ 3 / 6 * ((N : ℝ)⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul tendsto_inverse_panel_count_two :
      Tendsto (fun N : ℕ => c2 * (b - a) ^ 3 / 6 * ((N : ℝ)⁻¹) ^ 2)
        atTop (𝓝 (c2 * (b - a) ^ 3 / 6 * 0)))
  apply hlimit.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact (uniformCompositeTrapezoid_quadratic_error a b hN c0 c1 c2).symm

/-- Uniform composite trapezoidal quadrature of a quadratic polynomial converges
to its oriented integral. -/
theorem tendsto_uniformCompositeTrapezoid_quadratic (a b : ℝ) (c0 c1 c2 : ℝ) :
    Tendsto (fun N : ℕ => uniformCompositeTrapezoid
      (fun x => c0 + c1 * x + c2 * x ^ 2) a b N)
      atTop (𝓝 (∫ x in a..b, c0 + c1 * x + c2 * x ^ 2)) := by
  have hsum := (tendsto_uniformCompositeTrapezoid_quadratic_error a b c0 c1 c2).add
    (tendsto_const_nhds : Tendsto (fun _ : ℕ =>
      ∫ x in a..b, c0 + c1 * x + c2 * x ^ 2) atTop
        (𝓝 (∫ x in a..b, c0 + c1 * x + c2 * x ^ 2)))
  simpa using hsum

/-- Uniform composite trapezoidal absolute quadratic error tends to zero. -/
theorem tendsto_abs_uniformCompositeTrapezoid_quadratic_error (a b : ℝ) (c0 c1 c2 : ℝ) :
    Tendsto (fun N : ℕ =>
      |uniformCompositeTrapezoid (fun x => c0 + c1 * x + c2 * x ^ 2) a b N -
      (∫ x in a..b, c0 + c1 * x + c2 * x ^ 2)|) atTop (𝓝 0) := by
  simpa only [Real.norm_eq_abs, norm_zero] using
    (tendsto_uniformCompositeTrapezoid_quadratic_error a b c0 c1 c2).norm

/-- Affine composite trapezoidal values are eventually constantly the oriented
integral, hence converge to it. -/
theorem tendsto_uniformCompositeTrapezoid_affine (a b : ℝ) (c0 c1 : ℝ) :
    Tendsto (fun N : ℕ => uniformCompositeTrapezoid (fun x => c0 + c1 * x) a b N)
      atTop (𝓝 (∫ x in a..b, c0 + c1 * x)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact (uniformCompositeTrapezoid_affine_exact a b hN c0 c1).symm

#print axioms uniformCompositeTrapezoid
#print axioms uniformCompositeTrapezoid_affine_exact
#print axioms uniformCompositeTrapezoid_quadratic_error
#print axioms abs_uniformCompositeTrapezoid_quadratic_error
#print axioms tendsto_inverse_panel_count_two
#print axioms tendsto_uniformCompositeTrapezoid_quadratic_error
#print axioms tendsto_uniformCompositeTrapezoid_quadratic
#print axioms tendsto_abs_uniformCompositeTrapezoid_quadratic_error
#print axioms tendsto_uniformCompositeTrapezoid_affine

end GeoLean.Numerics.CompositeTrapezoidalConvergence

import GeoLean.Numerics.TrapezoidalPolynomialError

/-!
# Composite trapezoidal quadrature of affine and quadratic polynomials

For a real initial point `a`, panel width `h`, and panel count `N`, the uniform
mesh endpoints are `a + i * h`. Composite trapezoidal quadrature applies the
oriented one-panel trapezoidal rule on each consecutive pair of endpoints.

The composite rule is exact for every affine polynomial. For
`f x = c0 + c1 * x + c2 * x ^ 2`, the signed trapezoid-minus-integral error is
exactly `N * c2 * h ^ 3 / 6`. On a terminal mesh satisfying `b = a + N * h`,
this is `c2 * (b - a) * h ^ 2 / 6`. The proofs sum the one-panel polynomial
identities and adjacent interval integrals. No ordering or positivity hypothesis
is needed for these oriented identities; a positive panel count is used only to
identify `h` with `(b - a) / N` in the uniform-mesh corollaries.

These results are polynomial-specific. They do not assert a general
twice-differentiable composite trapezoidal-rule error theorem, stability, or
source-paper validation.
-/

namespace GeoLean.Numerics.CompositeTrapezoidalPolynomialError

open MeasureTheory
open scoped Interval
open TrapezoidalPolynomialError

/-- Endpoint `i` of the uniform oriented mesh with initial point `a` and panel
width `h`. Panels connect endpoints `i` and `i + 1`. -/
def panelEndpoint (a h : ℝ) (i : ℕ) : ℝ := a + (i : ℝ) * h

/-- Composite trapezoidal quadrature over `N` consecutive uniform panels, using
the existing one-panel trapezoidal rule on each pair of adjacent mesh endpoints. -/
noncomputable def compositeTrapezoid (f : ℝ → ℝ) (a h : ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N,
    (panelEndpoint a h (i + 1) - panelEndpoint a h i) / 2 *
      (f (panelEndpoint a h i) + f (panelEndpoint a h (i + 1)))

/-- Composite trapezoidal quadrature is exact for every real affine polynomial
on a uniform oriented mesh. -/
theorem compositeTrapezoid_affine_exact (a h : ℝ) (N : ℕ) (c0 c1 : ℝ) :
    compositeTrapezoid (fun x => c0 + c1 * x) a h N =
      ∫ x in a..panelEndpoint a h N, c0 + c1 * x := by
  have integrable (k : ℕ) (_ : k < N) :
      IntervalIntegrable (fun x : ℝ => c0 + c1 * x)
        volume (panelEndpoint a h k) (panelEndpoint a h (k + 1)) :=
    (by fun_prop : Continuous (fun x : ℝ => c0 + c1 * x)).intervalIntegrable _ _
  have joined :
      (∑ k ∈ Finset.range N,
        ∫ x in panelEndpoint a h k..panelEndpoint a h (k + 1), c0 + c1 * x) =
        ∫ x in a..panelEndpoint a h N, c0 + c1 * x := by
    simpa only [panelEndpoint, Nat.cast_zero, zero_mul, add_zero] using
      intervalIntegral.sum_integral_adjacent_intervals integrable
  simp_rw [compositeTrapezoid, trapezoid_affine_exact]
  exact joined

/-- The exact composite trapezoid-minus-integral error for a general real
quadratic polynomial on a uniform oriented mesh is `N * c2 * h ^ 3 / 6`. -/
theorem compositeTrapezoid_quadratic_error (a h : ℝ) (N : ℕ) (c0 c1 c2 : ℝ) :
    compositeTrapezoid (fun x => c0 + c1 * x + c2 * x ^ 2) a h N -
      (∫ x in a..panelEndpoint a h N, c0 + c1 * x + c2 * x ^ 2) =
      (N : ℝ) * c2 * h ^ 3 / 6 := by
  have integrable (k : ℕ) (_ : k < N) :
      IntervalIntegrable (fun x : ℝ => c0 + c1 * x + c2 * x ^ 2)
        volume (panelEndpoint a h k) (panelEndpoint a h (k + 1)) :=
    (by fun_prop : Continuous
      (fun x : ℝ => c0 + c1 * x + c2 * x ^ 2)).intervalIntegrable _ _
  have joined :
      (∑ k ∈ Finset.range N,
        ∫ x in panelEndpoint a h k..panelEndpoint a h (k + 1),
          c0 + c1 * x + c2 * x ^ 2) =
        ∫ x in a..panelEndpoint a h N, c0 + c1 * x + c2 * x ^ 2 := by
    simpa only [panelEndpoint, Nat.cast_zero, zero_mul, add_zero] using
      intervalIntegral.sum_integral_adjacent_intervals integrable
  have panel_error (i : ℕ) :
      (panelEndpoint a h (i + 1) - panelEndpoint a h i) / 2 *
          ((c0 + c1 * panelEndpoint a h i + c2 * panelEndpoint a h i ^ 2) +
            (c0 + c1 * panelEndpoint a h (i + 1) +
              c2 * panelEndpoint a h (i + 1) ^ 2)) -
        (∫ x in panelEndpoint a h i..panelEndpoint a h (i + 1),
          c0 + c1 * x + c2 * x ^ 2) = c2 * h ^ 3 / 6 := by
    rw [trapezoid_quadratic_error]
    congr 2
    simp only [panelEndpoint, Nat.cast_add, Nat.cast_one]
    ring
  rw [compositeTrapezoid, ← joined, ← Finset.sum_sub_distrib]
  simp_rw [panel_error]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- Composite trapezoidal quadrature is exact for a general real affine
polynomial through terminal point `b` of a uniform oriented mesh. -/
theorem compositeTrapezoid_affine_exact_terminal (a b h : ℝ) (N : ℕ)
    (hb : b = a + (N : ℝ) * h) (c0 c1 : ℝ) :
    compositeTrapezoid (fun x => c0 + c1 * x) a h N =
      ∫ x in a..b, c0 + c1 * x := by
  subst b
  exact compositeTrapezoid_affine_exact a h N c0 c1

/-- The terminal-mesh form of the exact quadratic composite trapezoidal error. -/
theorem compositeTrapezoid_quadratic_error_terminal (a b h : ℝ) (N : ℕ)
    (hb : b = a + (N : ℝ) * h) (c0 c1 c2 : ℝ) :
    compositeTrapezoid (fun x => c0 + c1 * x + c2 * x ^ 2) a h N -
      (∫ x in a..b, c0 + c1 * x + c2 * x ^ 2) =
      c2 * (b - a) * h ^ 2 / 6 := by
  subst b
  rw [show a + (N : ℝ) * h = panelEndpoint a h N by rfl,
    compositeTrapezoid_quadratic_error]
  simp only [panelEndpoint]
  ring

/-- The exact absolute quadratic composite trapezoidal error on a uniform
oriented mesh. -/
theorem abs_compositeTrapezoid_quadratic_error (a h : ℝ) (N : ℕ) (c0 c1 c2 : ℝ) :
    |compositeTrapezoid (fun x => c0 + c1 * x + c2 * x ^ 2) a h N -
      (∫ x in a..panelEndpoint a h N, c0 + c1 * x + c2 * x ^ 2)| =
      (N : ℝ) * |c2| * |h| ^ 3 / 6 := by
  rw [compositeTrapezoid_quadratic_error, abs_div, abs_mul, abs_mul, abs_pow]
  norm_num

/-- The exact absolute quadratic composite trapezoidal error through terminal
point `b` of a uniform oriented mesh. -/
theorem abs_compositeTrapezoid_quadratic_error_terminal (a b h : ℝ) (N : ℕ)
    (hb : b = a + (N : ℝ) * h) (c0 c1 c2 : ℝ) :
    |compositeTrapezoid (fun x => c0 + c1 * x + c2 * x ^ 2) a h N -
      (∫ x in a..b, c0 + c1 * x + c2 * x ^ 2)| =
      |c2| * |b - a| * |h| ^ 2 / 6 := by
  rw [compositeTrapezoid_quadratic_error_terminal a b h N hb,
    abs_div, abs_mul, abs_mul, abs_pow]
  norm_num

/-- On a positive panel-count uniform mesh with `h = (b - a) / N`, composite
trapezoidal quadrature is exact for every real affine polynomial. -/
theorem compositeTrapezoid_affine_exact_of_uniform_mesh (a b h : ℝ) (N : ℕ)
    (hN : 0 < N) (hh : h = (b - a) / (N : ℝ)) (c0 c1 : ℝ) :
    compositeTrapezoid (fun x => c0 + c1 * x) a h N =
      ∫ x in a..b, c0 + c1 * x := by
  apply compositeTrapezoid_affine_exact_terminal a b h N
  have hNreal : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  rw [hh]
  field_simp
  ring

/-- On a positive panel-count uniform mesh with `h = (b - a) / N`, the general
quadratic composite trapezoidal error has the exact terminal form. -/
theorem compositeTrapezoid_quadratic_error_of_uniform_mesh (a b h : ℝ) (N : ℕ)
    (hN : 0 < N) (hh : h = (b - a) / (N : ℝ)) (c0 c1 c2 : ℝ) :
    compositeTrapezoid (fun x => c0 + c1 * x + c2 * x ^ 2) a h N -
      (∫ x in a..b, c0 + c1 * x + c2 * x ^ 2) =
      c2 * (b - a) * h ^ 2 / 6 := by
  apply compositeTrapezoid_quadratic_error_terminal a b h N
  have hNreal : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  rw [hh]
  field_simp
  ring

/-- The exact absolute quadratic composite trapezoidal error on a positive
panel-count uniform mesh with `h = (b - a) / N`. -/
theorem abs_compositeTrapezoid_quadratic_error_of_uniform_mesh (a b h : ℝ) (N : ℕ)
    (hN : 0 < N) (hh : h = (b - a) / (N : ℝ)) (c0 c1 c2 : ℝ) :
    |compositeTrapezoid (fun x => c0 + c1 * x + c2 * x ^ 2) a h N -
      (∫ x in a..b, c0 + c1 * x + c2 * x ^ 2)| =
      |c2| * |b - a| * |h| ^ 2 / 6 := by
  rw [compositeTrapezoid_quadratic_error_of_uniform_mesh a b h N hN hh,
    abs_div, abs_mul, abs_mul, abs_pow]
  norm_num

#print axioms panelEndpoint
#print axioms compositeTrapezoid
#print axioms compositeTrapezoid_affine_exact
#print axioms compositeTrapezoid_quadratic_error
#print axioms compositeTrapezoid_affine_exact_terminal
#print axioms compositeTrapezoid_quadratic_error_terminal
#print axioms abs_compositeTrapezoid_quadratic_error
#print axioms abs_compositeTrapezoid_quadratic_error_terminal
#print axioms compositeTrapezoid_affine_exact_of_uniform_mesh
#print axioms compositeTrapezoid_quadratic_error_of_uniform_mesh
#print axioms abs_compositeTrapezoid_quadratic_error_of_uniform_mesh

end GeoLean.Numerics.CompositeTrapezoidalPolynomialError

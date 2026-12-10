import GeoLean.Numerics.SimpsonPolynomialError

/-!
# Composite Simpson quadrature of cubic and quartic polynomials

For a real initial point `a`, panel width `h`, and panel count `N`, the uniform
mesh endpoints are `a + i * h`. Composite Simpson quadrature applies the
oriented one-panel Simpson rule on each consecutive pair of endpoints.

The composite rule is exact for every polynomial of degree at most three. For
`f x = c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4`, the signed
Simpson-minus-integral error is exactly `N * c4 * h ^ 5 / 120`. On a terminal
mesh satisfying `b = a + N * h`, this is `c4 * (b - a) * h ^ 4 / 120`.
The proofs sum the one-panel polynomial identities and adjacent interval
integrals. No ordering or positivity hypothesis is needed for these oriented
identities; a positive panel count is used only to identify `h` with
`(b - a) / N` in the uniform-mesh corollaries.

These results are polynomial-specific. They do not assert a general
four-times-differentiable composite Simpson error theorem, stability, or
source-paper validation.
-/

namespace GeoLean.Numerics.CompositeSimpsonPolynomialError

open MeasureTheory
open scoped Interval
open SimpsonPolynomialError

/-- Endpoint `i` of the uniform oriented mesh with initial point `a` and panel
width `h`. Panels connect endpoints `i` and `i + 1`. -/
def panelEndpoint (a h : ℝ) (i : ℕ) : ℝ := a + (i : ℝ) * h

/-- Composite Simpson quadrature over `N` consecutive uniform panels, using the
existing one-panel Simpson rule on each pair of adjacent mesh endpoints. -/
noncomputable def compositeSimpson (f : ℝ → ℝ) (a h : ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N,
    simpson f (panelEndpoint a h i) (panelEndpoint a h (i + 1))

/-- Composite Simpson quadrature is exact for every real cubic polynomial on a
uniform oriented mesh. -/
theorem compositeSimpson_cubic_exact (a h : ℝ) (N : ℕ) (c0 c1 c2 c3 : ℝ) :
    compositeSimpson (fun x => c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3) a h N =
      ∫ x in a..panelEndpoint a h N, c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 := by
  have integrable (k : ℕ) (_ : k < N) :
      IntervalIntegrable (fun x : ℝ => c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3)
        volume (panelEndpoint a h k) (panelEndpoint a h (k + 1)) :=
    (by fun_prop : Continuous (fun x : ℝ => c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3)).intervalIntegrable _ _
  have joined :
      (∑ k ∈ Finset.range N,
        ∫ x in panelEndpoint a h k..panelEndpoint a h (k + 1),
          c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3) =
        ∫ x in a..panelEndpoint a h N, c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 := by
    simpa only [panelEndpoint, Nat.cast_zero, zero_mul, add_zero] using
      intervalIntegral.sum_integral_adjacent_intervals integrable
  simp_rw [compositeSimpson, simpson_cubic_exact]
  exact joined

/-- The exact composite Simpson-minus-integral error for a general real
quartic polynomial on a uniform oriented mesh is `N * c4 * h ^ 5 / 120`. -/
theorem compositeSimpson_quartic_error (a h : ℝ) (N : ℕ) (c0 c1 c2 c3 c4 : ℝ) :
    compositeSimpson
        (fun x => c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4) a h N -
      (∫ x in a..panelEndpoint a h N,
        c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4) =
      (N : ℝ) * c4 * h ^ 5 / 120 := by
  have integrable (k : ℕ) (_ : k < N) :
      IntervalIntegrable
        (fun x : ℝ => c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4)
        volume (panelEndpoint a h k) (panelEndpoint a h (k + 1)) :=
    (by fun_prop : Continuous
      (fun x : ℝ => c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4)).intervalIntegrable _ _
  have joined :
      (∑ k ∈ Finset.range N,
        ∫ x in panelEndpoint a h k..panelEndpoint a h (k + 1),
          c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4) =
        ∫ x in a..panelEndpoint a h N,
          c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4 := by
    simpa only [panelEndpoint, Nat.cast_zero, zero_mul, add_zero] using
      intervalIntegral.sum_integral_adjacent_intervals integrable
  have panel_error (i : ℕ) :
      simpson (fun x => c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4)
          (panelEndpoint a h i) (panelEndpoint a h (i + 1)) -
        (∫ x in panelEndpoint a h i..panelEndpoint a h (i + 1),
          c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4) =
        c4 * h ^ 5 / 120 := by
    rw [simpson_quartic_error]
    congr 2
    simp only [panelEndpoint, Nat.cast_add, Nat.cast_one]
    ring
  rw [compositeSimpson, ← joined, ← Finset.sum_sub_distrib]
  simp_rw [panel_error]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- Composite Simpson quadrature is exact for a general real cubic polynomial
through terminal point `b` of a uniform oriented mesh. -/
theorem compositeSimpson_cubic_exact_terminal (a b h : ℝ) (N : ℕ)
    (hb : b = a + (N : ℝ) * h) (c0 c1 c2 c3 : ℝ) :
    compositeSimpson (fun x => c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3) a h N =
      ∫ x in a..b, c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 := by
  subst b
  exact compositeSimpson_cubic_exact a h N c0 c1 c2 c3

/-- The terminal-mesh form of the exact quartic composite Simpson error. -/
theorem compositeSimpson_quartic_error_terminal (a b h : ℝ) (N : ℕ)
    (hb : b = a + (N : ℝ) * h) (c0 c1 c2 c3 c4 : ℝ) :
    compositeSimpson
        (fun x => c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4) a h N -
      (∫ x in a..b, c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4) =
      c4 * (b - a) * h ^ 4 / 120 := by
  subst b
  rw [show a + (N : ℝ) * h = panelEndpoint a h N by rfl,
    compositeSimpson_quartic_error]
  simp only [panelEndpoint]
  ring

/-- The exact absolute quartic composite Simpson error on a uniform oriented
mesh. -/
theorem abs_compositeSimpson_quartic_error (a h : ℝ) (N : ℕ)
    (c0 c1 c2 c3 c4 : ℝ) :
    |compositeSimpson
        (fun x => c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4) a h N -
      (∫ x in a..panelEndpoint a h N,
        c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4)| =
      (N : ℝ) * |c4| * |h| ^ 5 / 120 := by
  rw [compositeSimpson_quartic_error, abs_div, abs_mul, abs_mul, abs_pow]
  norm_num

/-- The exact absolute quartic composite Simpson error through terminal point
`b` of a uniform oriented mesh. -/
theorem abs_compositeSimpson_quartic_error_terminal (a b h : ℝ) (N : ℕ)
    (hb : b = a + (N : ℝ) * h) (c0 c1 c2 c3 c4 : ℝ) :
    |compositeSimpson
        (fun x => c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4) a h N -
      (∫ x in a..b, c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4)| =
      |c4| * |b - a| * |h| ^ 4 / 120 := by
  rw [compositeSimpson_quartic_error_terminal a b h N hb,
    abs_div, abs_mul, abs_mul, abs_pow]
  norm_num

/-- On a positive panel-count uniform mesh with `h = (b - a) / N`, composite
Simpson quadrature is exact for every real cubic polynomial. -/
theorem compositeSimpson_cubic_exact_of_uniform_mesh (a b h : ℝ) (N : ℕ)
    (hN : 0 < N) (hh : h = (b - a) / (N : ℝ)) (c0 c1 c2 c3 : ℝ) :
    compositeSimpson (fun x => c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3) a h N =
      ∫ x in a..b, c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 := by
  apply compositeSimpson_cubic_exact_terminal a b h N
  have hNreal : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  rw [hh]
  field_simp
  ring

/-- On a positive panel-count uniform mesh with `h = (b - a) / N`, the general
quartic composite Simpson error has the exact terminal form. -/
theorem compositeSimpson_quartic_error_of_uniform_mesh (a b h : ℝ) (N : ℕ)
    (hN : 0 < N) (hh : h = (b - a) / (N : ℝ)) (c0 c1 c2 c3 c4 : ℝ) :
    compositeSimpson
        (fun x => c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4) a h N -
      (∫ x in a..b, c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4) =
      c4 * (b - a) * h ^ 4 / 120 := by
  apply compositeSimpson_quartic_error_terminal a b h N
  have hNreal : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  rw [hh]
  field_simp
  ring

/-- The exact absolute quartic composite Simpson error on a positive
panel-count uniform mesh with `h = (b - a) / N`. -/
theorem abs_compositeSimpson_quartic_error_of_uniform_mesh (a b h : ℝ) (N : ℕ)
    (hN : 0 < N) (hh : h = (b - a) / (N : ℝ)) (c0 c1 c2 c3 c4 : ℝ) :
    |compositeSimpson
        (fun x => c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4) a h N -
      (∫ x in a..b, c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4)| =
      |c4| * |b - a| * |h| ^ 4 / 120 := by
  rw [compositeSimpson_quartic_error_of_uniform_mesh a b h N hN hh,
    abs_div, abs_mul, abs_mul, abs_pow]
  norm_num

#print axioms panelEndpoint
#print axioms compositeSimpson
#print axioms compositeSimpson_cubic_exact
#print axioms compositeSimpson_quartic_error
#print axioms compositeSimpson_cubic_exact_terminal
#print axioms compositeSimpson_quartic_error_terminal
#print axioms abs_compositeSimpson_quartic_error
#print axioms abs_compositeSimpson_quartic_error_terminal
#print axioms compositeSimpson_cubic_exact_of_uniform_mesh
#print axioms compositeSimpson_quartic_error_of_uniform_mesh
#print axioms abs_compositeSimpson_quartic_error_of_uniform_mesh

end GeoLean.Numerics.CompositeSimpsonPolynomialError

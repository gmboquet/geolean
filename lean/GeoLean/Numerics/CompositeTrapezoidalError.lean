import GeoLean.Numerics.CompositeTrapezoidalConvergence
import GeoLean.Numerics.TrapezoidalError

/-!
# General composite trapezoidal second-derivative error

This module sums the general one-panel Peano-kernel estimate over the existing
uniform oriented mesh. On a positive mesh with `N` panels of width `h`, a
uniform envelope `|f'' x| ≤ M` gives the composite error bound
`N * M * h ^ 3 / 12`. If the terminal point is `b = a + N * h`, this is
`M * (b - a) * h ^ 2 / 12`.

The first and second derivatives are supplied explicitly, together with their
interval integrability. The function itself need not be assumed integrable:
its derivative hypothesis gives continuity on each panel, which is sufficient
to join the panel integrals. On a fixed interval `a < b`, the terminal bound
also proves convergence of the absolute and signed errors to zero and of the
composite approximation to the interval integral under uniform refinement.
-/

namespace GeoLean.Numerics.CompositeTrapezoidalError

open Filter MeasureTheory Set
open scoped Interval Topology
open CompositeTrapezoidalPolynomialError CompositeTrapezoidalConvergence TrapezoidalError

private theorem panelEndpoint_mono {a h : ℝ} (hh : 0 ≤ h) :
    Monotone (panelEndpoint a h) := by
  intro i j hij
  unfold panelEndpoint
  exact add_le_add_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hh) a

private theorem panelEndpoint_zero (a h : ℝ) : panelEndpoint a h 0 = a := by
  simp [panelEndpoint]

/-- The composite signed error is the sum of the one-panel signed errors. This
identity is oriented and requires only integrability of `f` on each panel. -/
theorem compositeTrapezoid_sub_integral_eq_sum
    (f : ℝ → ℝ) (a h : ℝ) (N : ℕ)
    (hf_int : ∀ k < N, IntervalIntegrable f volume
      (panelEndpoint a h k) (panelEndpoint a h (k + 1))) :
    compositeTrapezoid f a h N - (∫ x in a..panelEndpoint a h N, f x) =
      ∑ k ∈ Finset.range N,
        (trapezoid f (panelEndpoint a h k) (panelEndpoint a h (k + 1)) -
          ∫ x in panelEndpoint a h k..panelEndpoint a h (k + 1), f x) := by
  have joined :
      (∑ k ∈ Finset.range N,
        ∫ x in panelEndpoint a h k..panelEndpoint a h (k + 1), f x) =
        ∫ x in a..panelEndpoint a h N, f x := by
    simpa only [panelEndpoint_zero] using
      (intervalIntegral.sum_integral_adjacent_intervals hf_int)
  simp only [compositeTrapezoid, trapezoid]
  rw [← joined, ← Finset.sum_sub_distrib]

/-- **General composite trapezoidal error bound on a positive oriented mesh.**
The derivatives hold on the full interval from `a` to `panelEndpoint a h N`,
the first and second derivatives are interval-integrable there, and `M` is a
uniform envelope for `|f''|`. The conclusion is the standard `N * M * h^3 / 12`
bound. -/
theorem abs_compositeTrapezoid_sub_integral_le
    (f f' f'' : ℝ → ℝ) (a h M : ℝ) (N : ℕ)
    (hN : 0 < N) (hh : 0 < h)
    (hf : ∀ x ∈ Icc a (panelEndpoint a h N), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc a (panelEndpoint a h N), HasDerivAt f' (f'' x) x)
    (hf'_int : IntervalIntegrable f' volume a (panelEndpoint a h N))
    (hf''_int : IntervalIntegrable f'' volume a (panelEndpoint a h N))
    (hf''_bound : ∀ x ∈ Icc a (panelEndpoint a h N), |f'' x| ≤ M) :
    |compositeTrapezoid f a h N - (∫ x in a..panelEndpoint a h N, f x)| ≤
      (N : ℝ) * M * h ^ 3 / 12 := by
  have hmono := panelEndpoint_mono (a := a) hh.le
  have haN : a ≤ panelEndpoint a h N := by
    simpa only [panelEndpoint_zero] using hmono hN.le
  have hpanel (k : ℕ) (hk : k < N) :
      |trapezoid f (panelEndpoint a h k) (panelEndpoint a h (k + 1)) -
        (∫ x in panelEndpoint a h k..panelEndpoint a h (k + 1), f x)| ≤
        M * h ^ 3 / 12 := by
    have hak : a ≤ panelEndpoint a h k := by
      simpa only [panelEndpoint_zero] using hmono (Nat.zero_le k)
    have hkk : panelEndpoint a h k ≤ panelEndpoint a h (k + 1) :=
      hmono (Nat.le_succ k)
    have hkN : panelEndpoint a h (k + 1) ≤ panelEndpoint a h N :=
      hmono hk
    have ha_succ : a ≤ panelEndpoint a h (k + 1) := hak.trans hkk
    have hsub : [[panelEndpoint a h k, panelEndpoint a h (k + 1)]] ⊆
        [[a, panelEndpoint a h N]] := by
      apply Set.uIcc_subset_uIcc <;>
        rw [uIcc_of_le haN]
      · exact ⟨hak, hkk.trans hkN⟩
      · exact ⟨ha_succ, hkN⟩
    have hlocal : ∀ x ∈ [[panelEndpoint a h k, panelEndpoint a h (k + 1)]],
        HasDerivAt f (f' x) x := by
      rw [uIcc_of_le hkk]
      intro x hx
      exact hf x ⟨hak.trans hx.1, hx.2.trans hkN⟩
    have hlocal' : ∀ x ∈ [[panelEndpoint a h k, panelEndpoint a h (k + 1)]],
        HasDerivAt f' (f'' x) x := by
      rw [uIcc_of_le hkk]
      intro x hx
      exact hf' x ⟨hak.trans hx.1, hx.2.trans hkN⟩
    have hlocal_bound : ∀ x ∈ Icc (panelEndpoint a h k) (panelEndpoint a h (k + 1)),
        |f'' x| ≤ M := by
      intro x hx
      exact hf''_bound x ⟨hak.trans hx.1, hx.2.trans hkN⟩
    have hwidth : panelEndpoint a h (k + 1) - panelEndpoint a h k = h := by
      simp only [panelEndpoint, Nat.cast_add, Nat.cast_one]
      ring
    have h := abs_trapezoid_sub_integral_le f f' f''
      (panelEndpoint a h k) (panelEndpoint a h (k + 1)) M hkk
      hlocal hlocal' (hf'_int.mono_set hsub) (hf''_int.mono_set hsub) hlocal_bound
    rwa [hwidth] at h
  have hf_int (k : ℕ) (hk : k < N) : IntervalIntegrable f volume
      (panelEndpoint a h k) (panelEndpoint a h (k + 1)) := by
    have hak : a ≤ panelEndpoint a h k := by
      simpa only [panelEndpoint_zero] using hmono (Nat.zero_le k)
    have hkk : panelEndpoint a h k ≤ panelEndpoint a h (k + 1) :=
      hmono (Nat.le_succ k)
    have hkN : panelEndpoint a h (k + 1) ≤ panelEndpoint a h N := hmono hk
    have hlocal : ∀ x ∈ [[panelEndpoint a h k, panelEndpoint a h (k + 1)]],
        HasDerivAt f (f' x) x := by
      rw [uIcc_of_le hkk]
      intro x hx
      exact hf x ⟨hak.trans hx.1, hx.2.trans hkN⟩
    exact (HasDerivAt.continuousOn hlocal).intervalIntegrable
  rw [compositeTrapezoid_sub_integral_eq_sum f a h N hf_int]
  calc
    |∑ k ∈ Finset.range N,
        (trapezoid f (panelEndpoint a h k) (panelEndpoint a h (k + 1)) -
          ∫ x in panelEndpoint a h k..panelEndpoint a h (k + 1), f x)|
        ≤ ∑ k ∈ Finset.range N,
          |trapezoid f (panelEndpoint a h k) (panelEndpoint a h (k + 1)) -
            ∫ x in panelEndpoint a h k..panelEndpoint a h (k + 1), f x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range N, M * h ^ 3 / 12 := by
      exact Finset.sum_le_sum fun k hk => hpanel k (Finset.mem_range.mp hk)
    _ = (N : ℝ) * M * h ^ 3 / 12 := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

/-- **Terminal form of the general composite bound.** The positive step and
count satisfy the oriented terminal-mesh equation `b = a + N * h`, and all
hypotheses are stated on `Icc a b`. -/
theorem abs_compositeTrapezoid_sub_integral_le_terminal
    (f f' f'' : ℝ → ℝ) (a b h M : ℝ) (N : ℕ)
    (hN : 0 < N) (hh : 0 < h) (hb : b = panelEndpoint a h N)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (hf'_int : IntervalIntegrable f' volume a b)
    (hf''_int : IntervalIntegrable f'' volume a b)
    (hf''_bound : ∀ x ∈ Icc a b, |f'' x| ≤ M) :
    |compositeTrapezoid f a h N - (∫ x in a..b, f x)| ≤
      M * (b - a) * h ^ 2 / 12 := by
  subst b
  have hbound := abs_compositeTrapezoid_sub_integral_le f f' f'' a h M N hN hh
    hf hf' hf'_int hf''_int hf''_bound
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  have hlength : panelEndpoint a h N - a = (N : ℝ) * h := by
    simp [panelEndpoint]
  rw [hlength]
  convert hbound using 1
  ring

/-- The standard `O(h^2)` bound for the existing uniform composite rule on
`a < b`, with mesh width `h = (b - a) / N`. -/
theorem abs_uniformCompositeTrapezoid_sub_integral_le
    (f f' f'' : ℝ → ℝ) (a b M : ℝ) (N : ℕ)
    (hN : 0 < N) (hab : a < b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (hf'_int : IntervalIntegrable f' volume a b)
    (hf''_int : IntervalIntegrable f'' volume a b)
    (hf''_bound : ∀ x ∈ Icc a b, |f'' x| ≤ M) :
    |uniformCompositeTrapezoid f a b N - (∫ x in a..b, f x)| ≤
      M * (b - a) * ((b - a) / (N : ℝ)) ^ 2 / 12 := by
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  have hh : 0 < (b - a) / (N : ℝ) := div_pos (sub_pos.mpr hab) hNreal
  have hb : b = panelEndpoint a ((b - a) / (N : ℝ)) N := by
    simp only [panelEndpoint]
    field_simp
    ring
  exact abs_compositeTrapezoid_sub_integral_le_terminal f f' f'' a b
    ((b - a) / (N : ℝ)) M N hN hh hb hf hf' hf'_int hf''_int hf''_bound

/-- The absolute general composite trapezoidal error tends to zero under
uniform refinement. The fixed interval is nondegenerate (`a < b`), so every
positive panel count has positive mesh width. -/
theorem tendsto_abs_uniformCompositeTrapezoid_sub_integral
    (f f' f'' : ℝ → ℝ) (a b M : ℝ) (hab : a < b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (hf'_int : IntervalIntegrable f' volume a b)
    (hf''_int : IntervalIntegrable f'' volume a b)
    (hf''_bound : ∀ x ∈ Icc a b, |f'' x| ≤ M) :
    Tendsto (fun N : ℕ =>
      |uniformCompositeTrapezoid f a b N - (∫ x in a..b, f x)|) atTop (𝓝 0) := by
  have hmajorant : Tendsto (fun N : ℕ =>
      (M * (b - a) ^ 3 / 12) * ((N : ℝ)⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul tendsto_inverse_panel_count_two :
      Tendsto (fun N : ℕ => (M * (b - a) ^ 3 / 12) * ((N : ℝ)⁻¹) ^ 2)
        atTop (𝓝 ((M * (b - a) ^ 3 / 12) * 0)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun _ : ℕ => (0 : ℝ))
    (h := fun N : ℕ => (M * (b - a) ^ 3 / 12) * ((N : ℝ)⁻¹) ^ 2)
    tendsto_const_nhds hmajorant (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  calc
    |uniformCompositeTrapezoid f a b N - (∫ x in a..b, f x)|
        ≤ M * (b - a) * ((b - a) / (N : ℝ)) ^ 2 / 12 :=
      abs_uniformCompositeTrapezoid_sub_integral_le f f' f'' a b M N hN hab
        hf hf' hf'_int hf''_int hf''_bound
    _ = (M * (b - a) ^ 3 / 12) * ((N : ℝ)⁻¹) ^ 2 := by
      have hNreal : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
      field_simp [hNreal]

/-- The signed general composite trapezoidal error tends to zero under uniform
refinement. -/
theorem tendsto_uniformCompositeTrapezoid_sub_integral
    (f f' f'' : ℝ → ℝ) (a b M : ℝ) (hab : a < b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (hf'_int : IntervalIntegrable f' volume a b)
    (hf''_int : IntervalIntegrable f'' volume a b)
    (hf''_bound : ∀ x ∈ Icc a b, |f'' x| ≤ M) :
    Tendsto (fun N : ℕ =>
      uniformCompositeTrapezoid f a b N - (∫ x in a..b, f x)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs, norm_zero] using
    tendsto_abs_uniformCompositeTrapezoid_sub_integral f f' f'' a b M hab
      hf hf' hf'_int hf''_int hf''_bound

/-- General composite trapezoidal quadrature converges to the interval integral
under uniform refinement. -/
theorem tendsto_uniformCompositeTrapezoid
    (f f' f'' : ℝ → ℝ) (a b M : ℝ) (hab : a < b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (hf'_int : IntervalIntegrable f' volume a b)
    (hf''_int : IntervalIntegrable f'' volume a b)
    (hf''_bound : ∀ x ∈ Icc a b, |f'' x| ≤ M) :
    Tendsto (fun N : ℕ => uniformCompositeTrapezoid f a b N) atTop
      (𝓝 (∫ x in a..b, f x)) := by
  have hsum := (tendsto_uniformCompositeTrapezoid_sub_integral f f' f'' a b M hab
    hf hf' hf'_int hf''_int hf''_bound).add
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => ∫ x in a..b, f x) atTop
        (𝓝 (∫ x in a..b, f x)))
  simpa using hsum

#print axioms compositeTrapezoid_sub_integral_eq_sum
#print axioms abs_compositeTrapezoid_sub_integral_le
#print axioms abs_compositeTrapezoid_sub_integral_le_terminal
#print axioms abs_uniformCompositeTrapezoid_sub_integral_le
#print axioms tendsto_abs_uniformCompositeTrapezoid_sub_integral
#print axioms tendsto_uniformCompositeTrapezoid_sub_integral
#print axioms tendsto_uniformCompositeTrapezoid

end GeoLean.Numerics.CompositeTrapezoidalError

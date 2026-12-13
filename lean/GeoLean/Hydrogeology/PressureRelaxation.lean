import GeoLean.Dynamics.FirstOrderBalance

/-! # A pressure pulse in a single communicating volume

One control volume, constant positive storage C, constant Darcy conductance
K to one fixed pressure H and no other sources. Pressure is signed to make
the response upward. Time zero is the first reading inside a rate plateau.
-/

namespace GeoLean.Hydrogeology.PressureRelaxation

open Set

/-- Integrate storage times pressure derivative equals inflow from the head.
The statement applies on a finite time window with only a right derivative. -/
theorem head_solution (p : ℝ → ℝ) {C K H T t : ℝ}
    (cap : 0 < C) (link : 0 < K) (cont : ContinuousOn p (Icc 0 T))
    (law : ∀ s ∈ Ico 0 T, HasDerivWithinAt p (K * (H - p s) / C) (Ici s) s)
    (time : t ∈ Icc 0 T) :
    p t = H - (H - p 0) * Real.exp (-(K / C * t)) := by
  have k := div_pos link cap
  have sol := GeoLean.Dynamics.FirstOrderBalance.affine_solution
    (fun s => p s - p 0) (K/C) ((H - p 0) * (K/C)) T k.ne' (by simp)
    (cont.sub continuousOn_const) (by
      intro s hs
      convert (law s hs).sub_const (p 0) using 1
      ring) t time
  rw [mul_div_cancel_right₀ _ k.ne'] at sol
  linarith

/-- The implicit finite-volume update has this unique value after any
number of equal steps. The capacity and step size are kept separate. -/
theorem implicit_solution (u : ℕ → ℝ) {C K H dt : ℝ} (cap : 0 < C)
    (link : 0 < K) (step : 0 < dt) (n : ℕ)
    (law : ∀ i < n, C * (u (i+1) - u i) = dt * K * (H - u (i+1))) :
    H - u n = (H - u 0) * (C / (C + dt * K))^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (fun i hi => law i (Nat.lt_succ_of_lt hi))
    rw [pow_succ, ← mul_assoc, ← h, ← mul_div_assoc]
    apply (eq_div_iff (add_pos cap (mul_pos step link)).ne').mpr
    linarith only [law n (Nat.lt_succ_self _)]

/-- With the same initial pressure the implicit scheme approaches the
target from below more slowly than the continuum solution. -/
theorem implicit_lag (p : ℝ → ℝ) (u : ℕ → ℝ) {C K H dt T : ℝ} (n : ℕ)
    (cap : 0 < C) (link : 0 < K) (step : 0 < dt)
    (start : u 0 = p 0) (below : p 0 ≤ H)
    (cont : ContinuousOn p (Icc 0 T))
    (law : ∀ s ∈ Ico 0 T, HasDerivWithinAt p (K * (H - p s) / C) (Ici s) s)
    (time : n * dt ∈ Icc 0 T)
    (scheme : ∀ i < n, C * (u (i+1) - u i) = dt * K * (H - u (i+1))) :
    u n ≤ p (n * dt) := by
  have est : Real.exp (-(K / C * dt)) ≤ C / (C + dt * K) := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply (div_le_div_iff₀ (Real.exp_pos _) (add_pos cap (mul_pos step link))).mpr
    have r := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (K/C*dt)) cap.le
    have id : K/C*dt*C = dt*K := by field_simp
    linarith
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le est n)
    (sub_nonneg.mpr below)
  rw [← Real.exp_nat_mul, show (n : ℝ) * -(K / C * dt) = -(K / C * (n * dt)) by ring] at h
  have hd := implicit_solution u cap link step n scheme
  rw [start] at hd
  rw [head_solution p cap link cont law time]
  linarith

/-- Both geometric responses have nonpositive second differences at equal
times, even when an interval contains multiple time steps. -/
theorem geometric_curvature {p q r H factor : ℝ}
    (first : H - q = (H - p) * factor)
    (second : H - r = (H - p) * factor^2) :
    p + r - 2*q = -(H-p) * (1-factor)^2 := by
  linarith only [first, second]

/-- In the four complete rate segments of Voelker Fig. 5.5 the measured
signed second differences at 180 min spacing have lower bounds 25, 26,
25 and 24 ordinate pixels before padding. Allow four further pixels per
reading and at most 271 pixels per 50 psi. -/
theorem trace_lower {p q r pixels scale e₀ e₁ e₂ : ℝ}
    (ink : 24 ≤ pixels) (axes : 0 < scale ∧ scale ≤ 271)
    (a : -4 ≤ e₀) (b : e₁ ≤ 4) (c : -4 ≤ e₂)
    (readout : (p + r - 2*q) * scale = 50 * (pixels + e₀ + e₂ - 2*e₁)) :
    1.47 < p + r - 2*q := by
  apply (mul_lt_mul_iff_left₀ axes.1).mp
  linarith [axes.2]

/-- Even a small numerical or measurement discrepancy cannot explain
the acceleration. At least one signed pressure misses by over 0.3675 psi. -/
theorem trace_gap {p q r a b c H factor : ℝ}
    (below : p ≤ H) (first : H - q = (H - p) * factor)
    (second : H - r = (H - p) * factor^2)
    (data : 1.47 < a + c - 2*b) :
    0.3675 < |p-a| ∨ 0.3675 < |q-b| ∨ 0.3675 < |r-c| := by
  have ht := geometric_curvature first second
  have hn := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr below))
    (sq_nonneg (1-factor))
  by_contra! h
  linarith [(abs_le.mp h.1).1, (abs_le.mp h.2.1).2, (abs_le.mp h.2.2).1]

theorem excludes_fixed_head (p : ℝ → ℝ) {C K H dt a b c : ℝ}
    (cap : 0 < C) (link : 0 < K) (step : 0 < dt) (below : p 0 ≤ H)
    (cont : ContinuousOn p (Icc 0 (2*dt)))
    (law : ∀ s ∈ Ico 0 (2*dt), HasDerivWithinAt p (K * (H - p s) / C) (Ici s) s)
    (data : 1.47 < a + c - 2*b) :
    0.3675 < |p 0-a| ∨ 0.3675 < |p dt-b| ∨ 0.3675 < |p (2*dt)-c| := by
  apply trace_gap (factor := Real.exp (-(K/C*dt))) below _ _ data
  · rw [head_solution p cap link cont law (show dt ∈ Icc 0 (2*dt) from ⟨step.le, by linarith⟩)]
    ring
  · rw [head_solution p cap link cont law (show 2*dt ∈ Icc 0 (2*dt) from ⟨by linarith, le_rfl⟩)]
    rw [show -(K/C*(2*dt)) = -(K/C*dt) + -(K/C*dt) by ring, Real.exp_add]
    ring

theorem excludes_implicit (u : ℕ → ℝ) {C K H dt a b c : ℝ} (m : ℕ)
    (cap : 0 < C) (link : 0 < K) (step : 0 < dt) (below : u 0 ≤ H)
    (scheme : ∀ i < 2*m, C * (u (i+1) - u i) = dt * K * (H - u (i+1)))
    (data : 1.47 < a + c - 2*b) :
    0.3675 < |u 0-a| ∨ 0.3675 < |u m-b| ∨ 0.3675 < |u (2*m)-c| := by
  apply trace_gap (factor := (C/(C+dt*K))^m) below _ _ data
  · exact implicit_solution u cap link step m (fun i hi => scheme i (by omega))
  · rw [implicit_solution u cap link step (2*m) scheme, Nat.mul_comm 2 m, pow_mul]

/-- In the same digitization the smallest signed rise across both
intervals before padding is 28 pixels. The two endpoint errors can
cost at most eight more pixels together. -/
theorem trace_rise {p r pixels scale e₀ e₂ : ℝ}
    (ink : 28 ≤ pixels) (axes : 0 < scale ∧ scale ≤ 271)
    (a : e₀ ≤ 4) (c : -4 ≤ e₂)
    (readout : (r - p) * scale = 50 * (pixels + e₂ - e₀)) :
    2.21 < r - p := by
  apply (mul_lt_mul_iff_left₀ axes.1).mp
  linarith [axes.2]

/-- Signed endpoint rise fixes the direction even when the driving head
is unknown. Applies to either exponential or implicit decay over the
observation interval. -/
theorem any_head_gap {p q r a b c H factor : ℝ}
    (damping : 0 ≤ factor ∧ factor ≤ 1)
    (first : H - q = (H - p) * factor)
    (second : H - r = (H - p) * factor^2)
    (rise : 2.21 < c-a) (data : 1.47 < a+c-2*b) :
    0.3675 < |p-a| ∨ 0.3675 < |q-b| ∨ 0.3675 < |r-c| := by
  by_cases h : p ≤ H
  · exact trace_gap h first second data
  have lower : H - p ≤ (H-p)*factor^2 := by
    have hf : factor^2 ≤ 1 := by nlinarith [damping.1, damping.2]
    simpa using mul_le_mul_of_nonpos_left hf (sub_nonpos.mpr (le_of_not_ge h))
  by_contra! bad
  linarith [(abs_le.mp bad.1).2, (abs_le.mp bad.2.2).1]

end GeoLean.Hydrogeology.PressureRelaxation

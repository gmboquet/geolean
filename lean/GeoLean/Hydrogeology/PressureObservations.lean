import GeoLean.Hydrogeology.PressureRelaxation

/-! # Uniform error bounds for sampled pressure responses

Sign the measurements in the direction of the observed rise. All three
samples use a common affine calibration. No pressure value or spacing
specific to one well is required. -/

namespace GeoLean.Hydrogeology.PressureObservations

open GeoLean.Hydrogeology.PressureRelaxation Set

/-- Convert an interval reading into lower bounds on rise and curvature.
The unused sides of the middle and last intervals can be left open. -/
theorem calibrated_bounds {a b c firstLo firstHi middleHi lastLo shift k : ℝ}
    (scale : 0 < k)
    (l : firstLo ≤ (a-shift)*k) (u : (a-shift)*k ≤ firstHi)
    (v : (b-shift)*k ≤ middleHi) (w : lastLo ≤ (c-shift)*k) :
    (lastLo-firstHi)/k ≤ c-a ∧ (firstLo+lastLo-2*middleHi)/k ≤ a+c-2*b := by
  constructor <;> apply (div_le_iff₀ scale).mpr <;> linarith

/-- Either the model decreases, or it rises with nonpositive curvature.
A uniform error budget must cover one of those two discrepancies. -/
theorem response_gap {p q r a b c H f ε : ℝ}
    (damping : 0 ≤ f ∧ f ≤ 1)
    (first : H - q = (H - p)*f) (second : H - r = (H - p)*f^2)
    (rise : 2*ε < c-a) (curve : 4*ε < a+c-2*b) :
    ε < |p-a| ∨ ε < |q-b| ∨ ε < |r-c| := by
  by_contra! bad
  obtain ⟨pa,ap⟩ := abs_le.mp bad.1
  obtain ⟨rc,cr⟩ := abs_le.mp bad.2.2
  by_cases h : p ≤ H
  · have hc := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr h))
      (sq_nonneg (1-f))
    linarith [geometric_curvature first second, (abs_le.mp bad.2.1).2]
  · have hf : f^2 ≤ 1 := by nlinarith [damping.1, damping.2]
    have lower := mul_le_mul_of_nonpos_left hf (sub_nonpos.mpr (le_of_not_ge h))
    linarith

/-- The storage law rules out a fit within ε at all three times, even
when the initial pressure and driving head are unknown. -/
theorem continuous_gap (p : ℝ → ℝ) {C K H t a b c ε : ℝ}
    (cap : 0 < C) (link : 0 < K) (step : 0 < t)
    (cont : ContinuousOn p (Icc 0 (2*t)))
    (law : ∀ s ∈ Ico 0 (2*t), HasDerivWithinAt p (K*(H-p s)/C) (Ici s) s)
    (rise : 2*ε < c-a) (curve : 4*ε < a+c-2*b) :
    ε < |p 0-a| ∨ ε < |p t-b| ∨ ε < |p (2*t)-c| := by
  apply response_gap (H := H) (f := Real.exp (-(K/C*t))) _ _ _ rise curve
  · exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_pos (div_pos link cap) step).le)⟩
  · rw [head_solution p cap link cont law (show t ∈ Icc 0 (2*t) from ⟨step.le, by linarith⟩)]
    ring
  · rw [head_solution p cap link cont law (show 2*t ∈ Icc 0 (2*t) from ⟨by linarith, le_rfl⟩)]
    rw [show -(K/C*(2*t)) = -(K/C*t) + -(K/C*t) by ring, Real.exp_add]
    ring

/-- Equal observation intervals can contain arbitrarily many equal
implicit steps. The same tolerance applies at each observation. -/
theorem implicit_gap (u : ℕ → ℝ) (m : ℕ) {C K H dt a b c ε : ℝ}
    (cap : 0 < C) (link : 0 < K) (step : 0 < dt)
    (law : ∀ i < 2*m, C*(u (i+1)-u i) = dt*K*(H-u (i+1)))
    (rise : 2*ε < c-a) (curve : 4*ε < a+c-2*b) :
    ε < |u 0-a| ∨ ε < |u m-b| ∨ ε < |u (2*m)-c| := by
  have base := div_pos cap (add_pos cap (mul_pos step link))
  have lt : C/(C+dt*K) < 1 :=
    (div_lt_one (add_pos cap (mul_pos step link))).mpr (by linarith [mul_pos step link])
  apply response_gap (H := H) (f := (C/(C+dt*K))^m)
    ⟨(pow_pos base _).le, pow_le_one₀ base.le lt.le⟩ _ _ rise curve
  · exact implicit_solution u cap link step m (fun i hi => law i (by omega))
  · rw [implicit_solution u cap link step (2*m) law, Nat.mul_comm 2 m, pow_mul]

end GeoLean.Hydrogeology.PressureObservations

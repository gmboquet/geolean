import GeoLean.Statistics.ProductionForecastConstraints

/-! # Physical units and identifiability of oil forecast scores

Daily volumes are at a common standard state. The field is a single
control volume. Recoverable stock and additions must be specified on the
same basis. No connected-volume or replenishment law is inferred from
attention weights. -/

namespace GeoLean.Statistics.ForecastEvaluation.Production

/-- Field accounting with a well boundary. No unreported outlet is allowed.
The stock constraint must hold at every prefix including the initial state. -/
theorem aggregate_feasibility {W : Type*} [Fintype W]
    (stock supply : ℕ → ℚ) (hours rate : ℕ → W → ℚ) (h : ℕ)
    (step : ∀ t, stock (t+1) = stock t + supply t - ∑ w, hours t w * rate t w) :
    (∀ n ≤ h, 0 ≤ stock n) ↔
    ∀ n ≤ h, (∑ t ∈ Finset.range n, ∑ w, hours t w * rate t w) ≤
      stock 0 + ∑ t ∈ Finset.range n, supply t :=
  GeoLean.Oil.ShaleGasProduction.feasible_prefixes stock supply
    (fun t => ∑ w, hours t w * rate t w) step h

/-- Hours times mean standard-volume production rate during on-stream time.
A shut-in row is incompatible with any nonzero produced volume in this model. -/
theorem operating_time {hours rate volume : ℝ} (ht : 0 ≤ hours) (hr : 0 ≤ rate)
    (law : volume = hours * rate) : 0 ≤ volume ∧ (hours = 0 → volume = 0) := by
  rw [law]
  exact ⟨mul_nonneg ht hr, fun eq => by rw [eq, zero_mul]⟩

/-- Recover absolute and squared error sums from a common affine inverse
transform. Divide by the same number of records for the means. -/
theorem scale_losses {I : Type*} (rows : Finset I) (p y : I → ℝ)
    (μ σ : ℝ) (hs : 0 ≤ σ) :
    (∑ i ∈ rows, |(μ+σ*p i) - (μ+σ*y i)|) = σ * ∑ i ∈ rows, |p i-y i| ∧
    (∑ i ∈ rows, ((μ+σ*p i) - (μ+σ*y i))^2) = σ^2 * ∑ i ∈ rows, (p i-y i)^2 := by
  constructor <;> rw [Finset.mul_sum] <;> apply Finset.sum_congr rfl <;> intro i _
  · rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hs]
  · ring

/-- Error in inverse transformation of a target, bounded independently
for each value, contributes at most 2δ MAE + δ² to MSE after averaging. -/
theorem target_roundoff (e d δ : ℝ) (bound : |d| ≤ δ) :
    abs (|e+d| - |e|) ≤ δ ∧ |(e+d)^2 - e^2| ≤ 2 * |e| * δ + δ^2 := by
  constructor
  · exact (abs_abs_sub_abs_le (e+d) e).trans (by simpa using bound)
  · rw [show (e+d)^2-e^2 = 2*e*d + d^2 by ring]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_pow]
    exact add_le_add (mul_le_mul_of_nonneg_left bound (by positivity))
      (pow_le_pow_left₀ (abs_nonneg _) bound _)

/-- Equal-size groups of size n/30. If a is a lead's mean absolute error
and b is the complementary mean, Jensen on the two groups bounds the
difference from the grand mean m, given the mean squared error q. -/
theorem lead_deviation {a b m q : ℝ}
    (mean : a + 29*b = 30*m) (jensen : a^2 + 29*b^2 ≤ 30*q) :
    (a-m)^2 ≤ 29*(q-m^2) := by
  rw [show a = 30*m - 29*b by linarith] at *
  nlinarith

/-- A concrete residual vector with one exceptional record and k equal
remaining errors. Negating every residual preserves both reported scores
but reverses the sign of total volume bias. -/
theorem opposite_totals (k m q t : ℝ) (count : 0 < k)
    (ht : 0 ≤ t) (hm : t < m) (variance : k*t^2 = q - m^2) :
    let x := m+k*t
    let y := m-t
    (|x| + k*|y| = (k+1)*m ∧ |-x| + k*|-y| = (k+1)*m) ∧
    (x^2 + k*y^2 = (k+1)*q ∧ (-x)^2 + k*(-y)^2 = (k+1)*q) ∧
    (0 < x+k*y ∧ -x+k*(-y) < 0) := by
  have mp : 0 < m := lt_of_le_of_lt ht hm
  have hx : 0 < m+k*t := by positivity
  have hy : 0 < m-t := sub_pos.mpr hm
  have eq : q = k*t^2 + m^2 := by linarith
  dsimp
  rw [abs_neg, abs_neg, abs_of_pos hx, abs_of_pos hy, eq]
  refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ?_, ?_⟩
  · exact add_pos hx (mul_pos count hy)
  · exact add_neg (neg_neg_of_pos hx) (mul_neg_of_pos_of_neg count (neg_neg_of_pos hy))

/-- The shape parameter exists throughout the strict interior of the
feasible moment range. -/
theorem spike_exists {m q k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (low : m^2 < q) (high : q < (k+1)*m^2) :
    ∃ t : ℝ, 0 ≤ t ∧ t < m ∧ k*t^2 = q-m^2 := by
  have h : 0 < (q-m^2)/k := div_pos (sub_pos.mpr low) hk
  refine ⟨Real.sqrt ((q-m^2)/k), Real.sqrt_nonneg _, ?_, ?_⟩
  · have bound : (q-m^2)/k < m^2 := (div_lt_iff₀ hk).mpr (by nlinarith)
    exact (Real.sqrt_lt' hm).mpr bound
  · rw [Real.sq_sqrt h.le, mul_div_cancel₀ _ hk.ne']

/-- For a reciprocal-convex decline, 2LR ≤ M(L+R) at three
equidistant positive heights. Fig. 6a readings contradict it, allowing
a shared baseline displacement and independent two-pixel trace errors. -/
theorem decline_three_points {l m r s : ℝ}
    (shift : -1 ≤ s ∧ s ≤ 1) (hl : 90+s ≤ l) (hr : 30.5+s ≤ r)
    (hm : m ≤ 45+s) : m*(l+r) < 2*l*r := by
  have a := mul_le_mul_of_nonneg_right hm (show 0 ≤ l+r by linarith [shift.1])
  have b := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*r-(45+s) by linarith [shift.1])
  have c := mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*(90+s)-(45+s) by linarith [shift.1])
  linarith only [shift.1, a, b, c]

end GeoLean.Statistics.ForecastEvaluation.Production

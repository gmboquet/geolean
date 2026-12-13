import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! # Normalized attention and linear readouts in production forecasting -/

namespace GeoLean.Statistics.ProductionForecastConstraints

section Attention

variable {Index : Type*} [Fintype Index]

noncomputable def attentionWeight (score : Index → ℝ) (i : Index) : ℝ :=
  Real.exp (score i) / ∑ j, Real.exp (score j)

theorem attention_denominator_pos [Nonempty Index] (score : Index → ℝ) :
    0 < ∑ i, Real.exp (score i) :=
  Finset.sum_pos (fun i _ => Real.exp_pos (score i)) Finset.univ_nonempty

theorem attention_weight_pos [Nonempty Index] (score : Index → ℝ) (i : Index) :
    0 < attentionWeight score i :=
  div_pos (Real.exp_pos _) (attention_denominator_pos score)

theorem attention_weights_sum_one [Nonempty Index] (score : Index → ℝ) :
    ∑ i, attentionWeight score i = 1 := by
  simp only [attentionWeight, ← Finset.sum_div]
  exact div_self (attention_denominator_pos score).ne'

/-- Equation (7), for a single coordinate of the context vector. -/
theorem attention_context_bounds [Nonempty Index] (score value : Index → ℝ)
    (lower upper : ℝ) (inRange : ∀ i, lower ≤ value i ∧ value i ≤ upper) :
    lower ≤ (∑ i, attentionWeight score i * value i) ∧
      (∑ i, attentionWeight score i * value i) ≤ upper := by
  have weightedBound (coordinate : ℝ) :
      (∑ i, attentionWeight score i * coordinate) = coordinate := by
    rw [← Finset.sum_mul, attention_weights_sum_one, one_mul]
  constructor
  · rw [← weightedBound lower]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (inRange i).1 (attention_weight_pos score i).le
  · rw [← weightedBound upper]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (inRange i).2 (attention_weight_pos score i).le

/-- Any nonzero fused feature allows a choice of linear output weights that
    gives a negative result, even when the context used normalized attention.
    This is an architectural counterexample for §2.4, independent of the
    learned checkpoints or the Volve observations. -/
theorem linear_readout_can_be_negative (feature : Index → ℝ) (active : Index)
    (nonzero : feature active ≠ 0) :
    ∃ coefficient : Index → ℝ, ∑ i, coefficient i * feature i = -1 := by
  classical
  refine ⟨fun i => if i = active then -(feature active)⁻¹ else 0, ?_⟩
  simp [ite_mul, nonzero]

end Attention

#print axioms attention_weight_pos
#print axioms attention_weights_sum_one
#print axioms attention_context_bounds
#print axioms linear_readout_can_be_negative

end GeoLean.Statistics.ProductionForecastConstraints

namespace GeoLean.Statistics.XiaoLearningDerivations

/-- Volve §§2.3–2.5. A z-score inverse transform does not restore positivity:
a nonzero fused feature admits readout weights giving a *physical-unit*
prediction of minus one standard deviation at any given mean and scale. -/
theorem volve_affine_decode_negative {Index : Type*} [Fintype Index]
    (feature : Index → ℝ) (active : Index) (present : feature active ≠ 0)
    (mean scale : ℝ) (positiveScale : 0 < scale) :
    ∃ weights : Index → ℝ,
      mean + scale * (∑ i, weights i * feature i) = -scale := by
  classical
  refine ⟨fun i => if i = active then (-mean / scale - 1) / feature active else 0, ?_⟩
  simp [ite_mul, present]
  field_simp [positiveScale.ne']
  ring

#print axioms volve_affine_decode_negative

end GeoLean.Statistics.XiaoLearningDerivations

namespace GeoLean.Statistics.ProductionForecastConstraints

/-! ### Recurrent-state, gate-order and arithmetic checks for the Volve model -/

/-- Eq. (3) resets the incoming coordinates before multiplying by W. The
released library resets the transformed coordinates. Allow the same
recurrent bias on each side. Equality for every hidden state at fixed gates
requires both the constant term and each coordinate coefficient to match. -/
theorem reset_order_iff {I : Type*} [Fintype I] (w : I → I → ℝ) (b r : I → ℝ) :
    (∀ (h : I → ℝ) (i : I),
      (∑ j, w i j * (r j * h j)) + b i =
        r i * ((∑ j, w i j * h j) + b i)) ↔
    ((∀ i, (1 - r i) * b i = 0) ∧ (∀ i j, (r j - r i) * w i j = 0)) := by
  classical
  constructor
  · intro heq
    have hb (i : I) : b i = r i * b i := by
      simpa using heq (fun _ => 0) i
    refine ⟨fun i => by linarith [hb i], ?_⟩
    intro i j
    have hx := heq (fun k => if k = j then 1 else 0) i
    simp [mul_ite] at hx
    linarith [hb i]
  · rintro ⟨hb,hw⟩ h i
    rw [mul_add, Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) ?_
    · intro j _
      linear_combination h j * hw i j
    · linarith [hb i]

/-- With sigmoid outputs strictly inside the unit interval, any nonzero
recurrent bias rules out equality as functions of h, even at h = 0. -/
theorem reset_order_zero_state {b r : ℝ} (gate : r < 1) (nonzero : b ≠ 0) :
    b ≠ r * b := by
  intro e
  exact mul_ne_zero (sub_ne_zero.mpr gate.ne') nonzero (by linarith : (1-r)*b=0)

/-- Eq. (4) uses the update gate for the candidate. Negating the gate
logit exchanges the two sigmoid coefficients exactly. -/
theorem update_gate_complement (x h candidate : ℝ) :
    (1 - 1 / (1 + Real.exp x)) * h + 1 / (1 + Real.exp x) * candidate =
    (1 - 1 / (1 + Real.exp (-x))) * candidate + 1 / (1 + Real.exp (-x)) * h := by
  rw [Real.exp_neg]
  have positive := Real.exp_pos x
  field_simp
  ring

/-- The zero-initialized recurrent state stays in the unit box for all
finite horizons under the gate and candidate bounds, including the
reverse encoder when t counts steps from the far end of the history. -/
theorem hidden_state_bounds (state gate candidate : ℕ → ℝ)
    (initial : |state 0| ≤ 1)
    (inside : ∀ t, gate t ∈ Set.Icc (0:ℝ) 1 ∧ |candidate t| ≤ 1)
    (step : ∀ t, state (t+1) =
      gate t * state t + (1 - gate t) * candidate t) (n : ℕ) : |state n| ≤ 1 := by
  induction n with
  | zero => exact initial
  | succ n ih =>
    obtain ⟨⟨hl, hu⟩, hc⟩ := inside n
    rw [step]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hl, abs_of_nonneg (sub_nonneg.mpr hu)]
    nlinarith [mul_le_mul_of_nonneg_left ih hl,
      mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hu)]

/-- A shared offset inside every exponential leaves the normalized
context unchanged. This justifies evaluating the unshifted quotient with
directed arithmetic while the floating implementation stabilizes softmax. -/
theorem attention_offset {I : Type*} [Fintype I] [Nonempty I]
    (score value : I → ℝ) (offset : ℝ) :
    (∑ i, Real.exp (score i - offset) * value i) /
      (∑ i, Real.exp (score i - offset)) =
    ∑ i, attentionWeight score i * value i := by
  simp only [Real.exp_sub, div_mul_eq_mul_div, attentionWeight, ← Finset.sum_div]
  exact div_div_div_cancel_right₀ (Real.exp_pos offset).ne' _ _

/-- Enclosing the prediction at a fixed observation transfers to the
absolute and squared point losses, including intervals crossing zero. -/
theorem point_loss_bounds {p a b y : ℝ} (hl : a ≤ p) (hu : p ≤ b) :
    let low := max (max (a-y) (y-b)) 0
    let high := max (y-a) (b-y)
    low ≤ |p-y| ∧ |p-y| ≤ high ∧ low^2 ≤ (p-y)^2 ∧ (p-y)^2 ≤ high^2 := by
  intro low high
  have lower : low ≤ |p-y| := by
    dsimp [low]
    exact max_le (max_le (by linarith [le_abs_self (p-y)])
      (by linarith [neg_le_abs (p-y)])) (abs_nonneg _)
  have upper : |p-y| ≤ high := by
    apply abs_le.mpr
    exact ⟨by linarith [show y-a ≤ high from le_max_left _ _],
      by linarith [show b-y ≤ high from le_max_right _ _]⟩
  have h0 : 0 ≤ low := le_max_right _ _
  exact ⟨lower, upper, by simpa using pow_le_pow_left₀ h0 lower 2,
    by simpa using pow_le_pow_left₀ (abs_nonneg _) upper 2⟩


/-- Aggregation with equal weights, once within each well and again over
the five test wells. This also covers unequal record counts per well. -/
theorem nested_mean_bounds {I : Type*} [Fintype I] [Nonempty I]
    {J : I → Type*} [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)]
    (low loss high : ∀ i, J i → ℝ)
    (point : ∀ i j, low i j ≤ loss i j ∧ loss i j ≤ high i j) :
    let avg := fun (f : ∀ i, J i → ℝ) =>
      (∑ i, (∑ j, f i j) / (Fintype.card (J i) : ℝ)) / (Fintype.card I : ℝ)
    avg low ≤ avg loss ∧ avg loss ≤ avg high := by
  intro avg
  have monotone (a b : ∀ i, J i → ℝ) (hab : ∀ i j, a i j ≤ b i j) :
      avg a ≤ avg b := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right ?_ (by positivity)
    exact Finset.sum_le_sum fun j _ => hab i j
  exact ⟨monotone _ _ fun i j => (point i j).1, monotone _ _ fun i j => (point i j).2⟩

end GeoLean.Statistics.ProductionForecastConstraints

namespace GeoLean.Statistics.AttentionForecasting

alias volve_affine_decode_negative :=
  GeoLean.Statistics.XiaoLearningDerivations.volve_affine_decode_negative

end GeoLean.Statistics.AttentionForecasting

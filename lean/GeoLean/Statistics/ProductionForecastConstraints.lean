import GeoLean.Physics
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# What production-forecast constraints imply

A stock balance gives a hard upper bound on cumulative production once the
modeled stock, net supply and produced amount use the same accounting basis.
Physical covariates supplied to a predictor do not supply that balance. For
the attention architecture of Chang et al. (2023), normalization of Eq. (6)
constrains the context weights, while a generic linear output can still
produce a negative value.
-/

namespace GeoLean.Statistics.ProductionForecastConstraints

structure Inventory where
  stock : ℚ
  cumulativeProduction : ℚ
  cumulativeSupply : ℚ

def advance (state : Inventory) (supply production : ℚ) : Inventory :=
  ⟨state.stock + supply - production, state.cumulativeProduction + production,
    state.cumulativeSupply + supply⟩

/-- Nonnegative supplied and produced amounts for a single accounted component.
    All routes out of the selected stock must be included in production here. -/
def AccountingStep (state next : Inventory) : Prop :=
  ∃ supply production : ℚ, 0 ≤ supply ∧ 0 ≤ production ∧
    production ≤ state.stock + supply ∧ next = advance state supply production

/-- Nonnegative terminal stock, monotone cumulative production, and exact
    accounting at every terminal of a finite admissible forecast history. -/
theorem trajectory_conserves {initial terminal : Inventory}
    (trace : GeoLean.Trajectory AccountingStep initial terminal)
    (initialStock : 0 ≤ initial.stock) :
    0 ≤ terminal.stock ∧ initial.cumulativeProduction ≤ terminal.cumulativeProduction ∧
      terminal.stock + (terminal.cumulativeProduction - initial.cumulativeProduction) =
        initial.stock + (terminal.cumulativeSupply - initial.cumulativeSupply) := by
  apply trace.invariant
    (property := fun state => 0 ≤ state.stock ∧
      initial.cumulativeProduction ≤ state.cumulativeProduction ∧
      state.stock + (state.cumulativeProduction - initial.cumulativeProduction) =
        initial.stock + (state.cumulativeSupply - initial.cumulativeSupply))
  · intro current next previous transition
    obtain ⟨supply, production, _, produced, available, rfl⟩ := transition
    obtain ⟨_, monotone, balance⟩ := previous
    simp only [advance]
    exact ⟨by linarith, by linarith, by linarith⟩
  · simpa using initialStock

theorem cumulative_within_supply {initial terminal : Inventory}
    (trace : GeoLean.Trajectory AccountingStep initial terminal)
    (initialStock : 0 ≤ initial.stock) :
    terminal.cumulativeProduction - initial.cumulativeProduction ≤
      initial.stock + (terminal.cumulativeSupply - initial.cumulativeSupply) := by
  obtain ⟨nonnegative, _, balance⟩ := trajectory_conserves trace initialStock
  linarith

/-- Normalize the first of two observations using the population mean and
    variance computed from both records. -/
noncomputable def fullTraceFirstZScore (past future : ℝ) : ℝ :=
  let mean := (past + future) / 2
  (past - mean) / Real.sqrt (((past - mean)^2 + (future - mean)^2) / 2)

/-- A changed future observation can change a standardized input available
    at forecast issue time even with an identical observed prefix. This
    applies to Eq. (9) when the scaler is fitted before the temporal split. -/
theorem full_trace_zscore_uses_future (past difference : ℝ) (positive : 0 < difference) :
    fullTraceFirstZScore past (past + difference) = -1 ∧
      fullTraceFirstZScore past (past - difference) = 1 := by
  have scaled (future : ℝ) :
      fullTraceFirstZScore past future =
        -((future - past) / 2) / |(future - past) / 2| := by
    have center : past - (past + future) / 2 = -((future - past) / 2) := by ring
    have variance :
        ((past - (past + future) / 2)^2 + (future - (past + future) / 2)^2) / 2 =
          ((future - past) / 2)^2 := by ring
    dsimp only [fullTraceFirstZScore]
    rw [variance, Real.sqrt_sq_eq_abs, center]
  have halfPositive : 0 < difference / 2 := by positivity
  have above : (past + difference - past) / 2 = difference / 2 := by ring
  have below : (past - difference - past) / 2 = -(difference / 2) := by ring
  constructor
  · rw [scaled, above, abs_of_pos halfPositive, neg_div, div_self halfPositive.ne']
  · rw [scaled, below, neg_neg, abs_neg, abs_of_pos halfPositive, div_self halfPositive.ne']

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

#print axioms trajectory_conserves
#print axioms cumulative_within_supply
#print axioms full_trace_zscore_uses_future
#print axioms attention_weight_pos
#print axioms attention_weights_sum_one
#print axioms attention_context_bounds
#print axioms linear_readout_can_be_negative

end GeoLean.Statistics.ProductionForecastConstraints

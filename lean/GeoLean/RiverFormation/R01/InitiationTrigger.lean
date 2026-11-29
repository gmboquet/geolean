import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Runoff and excess-work bounds for a fixed, ordered antecedent drainage network.
The field model, selected station chart, and rate envelopes are application premises. -/

namespace GeoLean.RiverFormation.R01.InitiationTrigger

noncomputable section

open MeasureTheory Set
open scoped BigOperators

structure Drainage (cells : ℕ) where
  weight : Fin cells → Fin cells → ℝ
  nonnegative : ∀ source target, 0 ≤ weight source target
  later : ∀ source target, target.val ≤ source.val → weight source target = 0
  rowBound : ∀ source, (∑ target, weight source target) ≤ 1

namespace Drainage

variable {cells : ℕ}

def Routes (drainage : Drainage cells) (runoff discharge : Fin cells → ℝ) : Prop :=
  ∀ target, discharge target = runoff target + ∑ source, discharge source * drainage.weight source target

def discharge (drainage : Drainage cells) (runoff : Fin cells → ℝ) (target : Fin cells) : ℝ :=
  runoff target + ∑ source : Fin cells,
    if _earlier : source.val < target.val then
      drainage.discharge runoff source * drainage.weight source target
    else 0
termination_by target.val

theorem discharge_routes (drainage : Drainage cells) (runoff : Fin cells → ℝ) :
    drainage.Routes runoff (drainage.discharge runoff) := by
  intro target
  conv_lhs => rw [discharge]
  congr 1
  apply Finset.sum_congr rfl
  intro source _
  split
  · rfl
  · rename_i notEarlier
    rw [drainage.later source target (Nat.le_of_not_gt notEarlier), mul_zero]

theorem routes_mono (drainage : Drainage cells) {lower upper qLower qUpper : Fin cells → ℝ}
    (runoffOrder : ∀ node, lower node ≤ upper node)
    (lowerRoutes : drainage.Routes lower qLower) (upperRoutes : drainage.Routes upper qUpper) :
    ∀ node, qLower node ≤ qUpper node := by
  intro node
  generalize counterEq : node.val = counter
  induction counter using Nat.strong_induction_on generalizing node with
  | h counter ih =>
    rw [lowerRoutes node, upperRoutes node]
    apply add_le_add (runoffOrder node)
    apply Finset.sum_le_sum
    intro source _
    by_cases earlier : source.val < node.val
    · exact mul_le_mul_of_nonneg_right (ih source.val (counterEq ▸ earlier) source rfl)
        (drainage.nonnegative source node)
    · simp [drainage.later source node (Nat.le_of_not_gt earlier)]

theorem routes_unique (drainage : Drainage cells) {runoff q₁ q₂ : Fin cells → ℝ}
    (first : drainage.Routes runoff q₁) (second : drainage.Routes runoff q₂) : q₁ = q₂ := by
  funext node
  exact le_antisymm (drainage.routes_mono (fun _ => le_rfl) first second node)
    (drainage.routes_mono (fun _ => le_rfl) second first node)

def exportFraction (drainage : Drainage cells) (source : Fin cells) : ℝ :=
  1 - ∑ target, drainage.weight source target

theorem exportFraction_nonnegative (drainage : Drainage cells) (source : Fin cells) :
    0 ≤ drainage.exportFraction source := sub_nonneg.mpr (drainage.rowBound source)

/-- Routing and all outlet exports account for the complete source rate with zero storage. -/
theorem export_eq_runoff (drainage : Drainage cells) {runoff discharge : Fin cells → ℝ}
    (routes : drainage.Routes runoff discharge) :
    (∑ source, discharge source * drainage.exportFraction source) = ∑ source, runoff source := by
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl (fun target _ => routes target)
  rw [Finset.sum_add_distrib, Finset.sum_comm] at total
  calc
    (∑ source, discharge source * drainage.exportFraction source) =
        (∑ source, discharge source) - ∑ source, discharge source * ∑ target, drainage.weight source target := by
          simp [exportFraction, mul_sub, Finset.sum_sub_distrib]
    _ = ∑ source, runoff source := by
        simp_rw [Finset.mul_sum]
        linarith

/-- Lower and upper runoff solve the same drainage equations as each bounded realization. -/
theorem discharge_enclosed (drainage : Drainage cells) {lower actual upper actualFlow : Fin cells → ℝ}
    (lowerBound : ∀ node, lower node ≤ actual node) (upperBound : ∀ node, actual node ≤ upper node)
    (actualRoutes : drainage.Routes actual actualFlow) (node : Fin cells) :
    drainage.discharge lower node ≤ actualFlow node ∧ actualFlow node ≤ drainage.discharge upper node :=
  ⟨drainage.routes_mono lowerBound (drainage.discharge_routes lower) actualRoutes node,
    drainage.routes_mono upperBound actualRoutes (drainage.discharge_routes upper) node⟩

theorem discharge_nonnegative (drainage : Drainage cells) {runoff : Fin cells → ℝ}
    (nonnegativeRunoff : ∀ node, 0 ≤ runoff node) (node : Fin cells) :
    0 ≤ drainage.discharge runoff node := by
  have zeroRoutes : drainage.Routes (fun _ => 0) (fun _ => 0) := by
    intro target
    simp
  exact drainage.routes_mono nonnegativeRunoff zeroRoutes (drainage.discharge_routes runoff) node

end Drainage

def excessPower (factor slope discharge critical : ℝ) : ℝ :=
  max 0 ((factor * slope) * discharge - critical)

theorem excessPower_mono {factor critical lowerSlope upperSlope lowerFlow upperFlow : ℝ}
    (factorNonnegative : 0 ≤ factor) (slopeNonnegative : 0 ≤ lowerSlope) (flowNonnegative : 0 ≤ lowerFlow)
    (slopeOrder : lowerSlope ≤ upperSlope) (flowOrder : lowerFlow ≤ upperFlow) :
    excessPower factor lowerSlope lowerFlow critical ≤ excessPower factor upperSlope upperFlow critical := by
  unfold excessPower
  apply max_le_max le_rfl
  apply sub_le_sub_right
  exact mul_le_mul (mul_le_mul_of_nonneg_left slopeOrder factorNonnegative) flowOrder flowNonnegative
    (mul_nonneg factorNonnegative (slopeNonnegative.trans slopeOrder))

def workAt (rate : ℝ → ℝ) (initial start time : ℝ) : ℝ := initial + ∫ x in start..time, rate x

/-- Integrating a measurable, interval-integrable rate in one registered window preserves the envelopes. -/
theorem workAt_enclosed {rate : ℝ → ℝ} {start time initial initialLower initialUpper lower upper : ℝ}
    (ordered : start ≤ time) (integrable : IntervalIntegrable rate volume start time)
    (initialLo : initialLower ≤ initial) (initialHi : initial ≤ initialUpper)
    (bounds : ∀ instant ∈ Ioo start time, lower ≤ rate instant ∧ rate instant ≤ upper) :
    initialLower + lower * (time - start) ≤ workAt rate initial start time ∧
      workAt rate initial start time ≤ initialUpper + upper * (time - start) := by
  have lowerIntegral := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) ordered
    ((continuous_const (y := lower)).intervalIntegrable start time) integrable
    (fun instant member => (bounds instant member).1)
  have upperIntegral := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) ordered
    integrable ((continuous_const (y := upper)).intervalIntegrable start time)
    (fun instant member => (bounds instant member).2)
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (time - start)] at lowerIntegral upperIntegral
  exact ⟨add_le_add initialLo lowerIntegral, add_le_add initialHi upperIntegral⟩

theorem workAt_append {rate : ℝ → ℝ} {initial start middle finish : ℝ}
    (first : IntervalIntegrable rate volume start middle) (second : IntervalIntegrable rate volume middle finish) :
    workAt rate initial start finish = workAt rate (workAt rate initial start middle) middle finish := by
  simp only [workAt, add_assoc, intervalIntegral.integral_add_adjacent_intervals first second]

theorem workAt_continuous {rate : ℝ → ℝ} (initial start : ℝ)
    (integrable : ∀ a b, IntervalIntegrable rate volume a b) : Continuous (workAt rate initial start) := by
  simpa only [workAt] using continuous_const.add (intervalIntegral.continuous_primitive integrable start)

def affineContact (start initial rate threshold : ℝ) : ℝ := start + (threshold - initial) / rate

/-- The affine envelope has its first contact at the implemented quotient when the threshold is attained. -/
theorem affineContact_spec {start finish initial rate threshold : ℝ}
    (ordered : start < finish) (below : initial < threshold)
    (attains : threshold ≤ initial + rate * (finish - start)) :
    let contact := affineContact start initial rate threshold
    contact ∈ Ioc start finish ∧ initial + rate * (contact - start) = threshold ∧
      ∀ time < contact, initial + rate * (time - start) < threshold := by
  have positive : 0 < rate := by
    by_contra! nonpositive
    have := mul_nonpos_of_nonpos_of_nonneg nonpositive (sub_nonneg.mpr ordered.le)
    linarith
  have quotient : (threshold - initial) / rate ≤ finish - start := (div_le_iff₀ positive).2 (by linarith [mul_comm rate (finish - start)])
  have attained : initial + rate * (affineContact start initial rate threshold - start) = threshold := by
    simp only [affineContact, add_sub_cancel_left, mul_comm rate]
    rw [div_mul_cancel₀ _ positive.ne']
    ring
  refine ⟨⟨?_, ?_⟩, attained, ?_⟩
  · exact lt_add_of_pos_right _ (div_pos (sub_pos.mpr below) positive)
  · unfold affineContact
    linarith
  · intro time earlier
    rw [← attained]
    exact add_lt_add_left (mul_lt_mul_of_pos_left (sub_lt_sub_right earlier _) positive) _

/-- Before possible contact the upper envelope excludes every crossing. -/
theorem threshold_excluded {work upper : ℝ → ℝ} {start finish threshold : ℝ}
    (enclosed : ∀ time ∈ Icc start finish, work time ≤ upper time)
    (strictUpper : ∀ time ∈ Icc start finish, upper time < threshold) :
    ∀ time ∈ Icc start finish, work time < threshold :=
  fun time ht => (enclosed time ht).trans_lt (strictUpper time ht)

/-- An attained lower contact yields an actual first reach. Upper exclusion gives its lower time bound. -/
theorem firstContact_enclosed {work lower upper : ℝ → ℝ} {start finish possible guaranteed threshold : ℝ}
    (continuousWork : Continuous work)
    (enclosed : ∀ time ∈ Icc start finish, lower time ≤ work time ∧ work time ≤ upper time)
    (beforePossible : ∀ time ∈ Icc start finish, time < possible → upper time < threshold)
    (guaranteedInWindow : guaranteed ∈ Icc start finish) (lowerAttains : threshold ≤ lower guaranteed) :
    ∃ first ∈ Icc start finish, possible ≤ first ∧ first ≤ guaranteed ∧ threshold ≤ work first ∧
      ∀ time ∈ Icc start finish, time < first → work time < threshold := by
  let reached := Icc start finish ∩ {time | threshold ≤ work time}
  have compact : IsCompact reached := isCompact_Icc.inter_right (isClosed_le continuous_const continuousWork)
  have reachedBy : guaranteed ∈ reached := ⟨guaranteedInWindow, lowerAttains.trans (enclosed _ guaranteedInWindow).1⟩
  obtain ⟨first, member, least⟩ := compact.exists_isLeast ⟨guaranteed, reachedBy⟩
  have lowerBound : possible ≤ first := by
    by_contra! early
    exact (not_lt_of_ge member.2) ((enclosed first member.1).2.trans_lt (beforePossible first member.1 early))
  refine ⟨first, member.1, lowerBound, least reachedBy, member.2, ?_⟩
  intro time inWindow early
  by_contra! hasReached
  exact (not_le_of_gt early) (least ⟨inWindow, hasReached⟩)

end

end GeoLean.RiverFormation.R01.InitiationTrigger

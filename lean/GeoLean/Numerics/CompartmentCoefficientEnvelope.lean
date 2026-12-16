import GeoLean.Numerics.PairedInputComparison
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Coordinatewise affine compartment envelopes. A growth shift makes each
column substochastic. Routing its remaining deficit to an inert sink makes
that shift conservative. Comparison of actual continuous flows against the
aligned iterates still requires the applicable solution representation. -/

namespace GeoLean.Numerics.CompartmentCoefficientEnvelope

open ConservativeCompartmentSeries PairedInputComparison
open scoped BigOperators Topology

section CoefficientOrder

variable {Cell : Type*} [Fintype Cell]

theorem transition_coefficient_order (lower upper : Cell → Cell → ℝ)
    (state : Cell → ℝ) (coefficients : ∀ i j, lower i j ≤ upper i j)
    (statePositive : ∀ j, 0 ≤ state j) (i : Cell) :
    transition lower state i ≤ transition upper state i := by
  exact Finset.sum_le_sum (fun j _ =>
    mul_le_mul_of_nonneg_right (coefficients i j) (statePositive j))

theorem transition_affine_defect (reference actual : Cell → Cell → ℝ)
    (state referenceSource actualSource : Cell → ℝ) (i : Cell) :
    (transition actual state i + actualSource i) -
      (transition reference state i + referenceSource i) =
        transition (fun i j => actual i j - reference i j) state i +
          (actualSource i - referenceSource i) := by
  simp only [transition, sub_mul, Finset.sum_sub_distrib]
  ring

theorem transition_scale (matrix : Cell → Cell → ℝ) (state : Cell → ℝ)
    (scale : ℝ) (i : Cell) :
    transition matrix (fun j => scale * state j) i =
      scale * transition matrix state i := by
  simp only [transition, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Componentwise order of all fixed-rate updates with positive kernels. -/
theorem ordered_positive_affine_updates
    (lower upper : Cell → Cell → ℝ)
    (lowerOpening upperOpening lowerSource upperSource : Cell → ℝ)
    (coefficients : ∀ i j, lower i j ≤ upper i j)
    (lowerPositive : ∀ i j, 0 ≤ lower i j)
    (lowerOpeningPositive : ∀ i, 0 ≤ lowerOpening i)
    (lowerSourcePositive : ∀ i, 0 ≤ lowerSource i)
    (openingOrder : ∀ i, lowerOpening i ≤ upperOpening i)
    (sourceOrder : ∀ i, lowerSource i ≤ upperSource i) :
    ∀ n i, iterate lower lowerOpening lowerSource n i ≤
      iterate upper upperOpening upperSource n i := by
  apply ordered_affine_iterates lower upper lowerOpening upperOpening lowerSource upperSource
    (fun i j => (lowerPositive i j).trans (coefficients i j)) openingOrder
  intro n i
  exact add_le_add
    (transition_coefficient_order lower upper _ coefficients
      (iterate_nonnegative lower lowerOpening lowerSource lowerPositive
        lowerOpeningPositive lowerSourcePositive n) i)
    (sourceOrder i)

end CoefficientOrder

section ConservativeCompletion

variable {Cell : Type*} [Fintype Cell] [DecidableEq Cell]

/-- The extra coordinate receives each shifted column's deficit. Its
own column is zero, so material in the sink cannot feed back. -/
def shiftedWithSink (matrix : Cell → Cell → ℝ) (growth : ℝ) : Option Cell → Option Cell → ℝ
  | some i, some j => matrix i j - if i = j then growth else 0
  | none, some j => growth - ∑ i, matrix i j
  | _, none => 0

theorem shifted_sink_capacity (matrix : Cell → Cell → ℝ) (growth : ℝ)
    (columnBound : ∀ j, (∑ i, matrix i j) ≤ growth) :
    ∀ j, 0 ≤ shiftedWithSink matrix growth none (some j) := by
  intro j
  exact sub_nonneg.mpr (columnBound j)

theorem shifted_sink_offdiagonal (matrix : Cell → Cell → ℝ) (growth : ℝ)
    (metzler : ∀ i j, i ≠ j → 0 ≤ matrix i j)
    (columnBound : ∀ j, (∑ i, matrix i j) ≤ growth) :
    ∀ i j, i ≠ j → 0 ≤ shiftedWithSink matrix growth i j := by
  intro i j distinct
  cases j with
  | none => cases i <;> simp [shiftedWithSink]
  | some j =>
    cases i with
    | none => exact shifted_sink_capacity matrix growth columnBound j
    | some i =>
      have h : i ≠ j := fun same => distinct (congrArg some same)
      simpa [shiftedWithSink, h] using metzler i j h

theorem shifted_sink_column_conserves (matrix : Cell → Cell → ℝ) (growth : ℝ) :
    ∀ j, (∑ i, shiftedWithSink matrix growth i j) = 0 := by
  intro j
  cases j with
  | none =>
    have hzero (i : Option Cell) : shiftedWithSink matrix growth i none = 0 := by
      cases i <;> rfl
    simp only [hzero, Finset.sum_const_zero]
  | some j =>
    rw [Fintype.sum_option]
    simp only [shiftedWithSink, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    ring

/-- A common shift preserves the ordering of every live coefficient,
including the diagonal. Synthetic sink values need no ordering across models. -/
theorem shifted_live_coefficient_order (lower upper : Cell → Cell → ℝ) (growth : ℝ)
    (coefficients : ∀ i j, lower i j ≤ upper i j) (i j : Cell) :
    shiftedWithSink lower growth (some i) (some j) ≤
      shiftedWithSink upper growth (some i) (some j) := by
  exact sub_le_sub_right (coefficients i j) _

/-- Taking a live coordinate is independent of the extra scalar's value. -/
theorem shifted_sink_live_action (matrix : Cell → Cell → ℝ) (growth sink : ℝ)
    (state : Cell → ℝ) (i : Cell) :
    transition (shiftedWithSink matrix growth) (fun j => j.elim sink state) (some i) =
      transition matrix state i - growth * state i := by
  have hzero : shiftedWithSink matrix growth (some i) none = 0 := rfl
  simp only [transition, Fintype.sum_option, hzero, Option.elim_some, zero_mul, zero_add,
    shiftedWithSink, sub_mul, ite_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

/-- The scaled solution solves the live block of the conservative
completion with the compensating exponential applied to its source. -/
theorem discounted_affine_derivative (matrix : Cell → Cell → ℝ)
    (state : ℝ → Cell → ℝ) (source : Cell → ℝ) (growth time : ℝ) (i : Cell)
    (actual : HasDerivAt (fun t => state t i)
      (transition matrix (state time) i + source i) time) :
    HasDerivAt (fun t => Real.exp (-(growth * t)) * state t i)
      (transition (shiftedWithSink matrix growth)
        (fun j => j.elim 0 (fun k => Real.exp (-(growth * time)) * state time k)) (some i) +
          Real.exp (-(growth * time)) * source i) time := by
  have factor : HasDerivAt (fun t => Real.exp (-(growth * t)))
      (Real.exp (-(growth * time)) * (-growth)) time := by
    simpa only [id_eq, mul_one, Pi.neg_apply] using ((hasDerivAt_id time).const_mul growth).neg.exp
  convert factor.fun_mul actual using 1
  rw [shifted_sink_live_action, transition_scale]
  ring

end ConservativeCompletion

/-- For a nonnegative source, replacing its compensating decay by one
produces an upper source on a forward time support. -/
theorem discounted_source_le_upper {growth time source cap : ℝ}
    (growthPositive : 0 ≤ growth) (timePositive : 0 ≤ time)
    (sourcePositive : 0 ≤ source) (sourceBound : source ≤ cap) :
    Real.exp (-(growth * time)) * source ≤ cap := by
  have h : Real.exp (-(growth * time)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg growthPositive timePositive))
  exact (mul_le_mul_of_nonneg_right h sourcePositive).trans (by simpa using sourceBound)

theorem reciprocal_decay_upper {exponent decayLower : ℝ}
    (positive : 0 < decayLower) (decayBound : decayLower ≤ Real.exp (-exponent)) :
    Real.exp exponent ≤ 1 / decayLower := by
  simpa [Real.exp_neg, one_div] using one_div_le_one_div_of_le positive decayBound

/-- Reconstruct an upper coordinate from a normalized enclosure and a
certified rational upper bound on its exponential growth factor. -/
theorem restore_growth_upper {exponent value normalizedUpper gainUpper : ℝ}
    (normalizedBound : Real.exp (-exponent) * value ≤ normalizedUpper)
    (normalizedPositive : 0 ≤ normalizedUpper) (gainBound : Real.exp exponent ≤ gainUpper) :
    value ≤ gainUpper * normalizedUpper := by
  calc
    value = Real.exp exponent * (Real.exp (-exponent) * value) := by
      rw [← mul_assoc, ← Real.exp_add]
      simp
    _ ≤ Real.exp exponent * normalizedUpper :=
      mul_le_mul_of_nonneg_left normalizedBound (Real.exp_pos _).le
    _ ≤ gainUpper * normalizedUpper := mul_le_mul_of_nonneg_right gainBound normalizedPositive

/-- A gain carried across several time supports uses their summed exponent. -/
theorem piecewise_growth_product {Step : Type*} (steps : Finset Step)
    (gainUpper exponent : Step → ℝ)
    (bound : ∀ k ∈ steps, Real.exp (exponent k) ≤ gainUpper k) :
    Real.exp (∑ k ∈ steps, exponent k) ≤ ∏ k ∈ steps, gainUpper k := by
  rw [Real.exp_sum]
  exact Finset.prod_le_prod (fun k _ => (Real.exp_pos (exponent k)).le) bound

#print axioms transition_coefficient_order
#print axioms transition_affine_defect
#print axioms transition_scale
#print axioms ordered_positive_affine_updates
#print axioms shifted_sink_capacity
#print axioms shifted_sink_offdiagonal
#print axioms shifted_sink_column_conserves
#print axioms shifted_live_coefficient_order
#print axioms shifted_sink_live_action
#print axioms discounted_affine_derivative
#print axioms discounted_source_le_upper
#print axioms reciprocal_decay_upper
#print axioms restore_growth_upper
#print axioms piecewise_growth_product

end GeoLean.Numerics.CompartmentCoefficientEnvelope

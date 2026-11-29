import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An integral comparison for scalar nonexpansive motion with measurable forcing. -/
namespace GeoLean.RiverFormation.R04.IntegralContraction

open MeasureTheory Set

structure Trace (rate state : ℝ → ℝ) (left right : ℝ) : Prop where
  ordered : left ≤ right
  integrable : IntervalIntegrable rate volume left right
  equation : ∀ time ∈ Icc left right, state time = state left + ∫ instant in left..time, rate instant

private theorem integrableWithin {rate : ℝ → ℝ} {left right start finish : ℝ}
    (integrable : IntervalIntegrable rate volume left right) (startInside : left ≤ start)
    (ordered : start ≤ finish) (finishInside : finish ≤ right) : IntervalIntegrable rate volume start finish := by
  apply integrable.mono_set
  rw [uIcc_of_le ordered, uIcc_of_le (startInside.trans (ordered.trans finishInside))]
  exact Icc_subset_Icc startInside finishInside

theorem Trace.continuousOn {rate state : ℝ → ℝ} {left right : ℝ} (trace : Trace rate state left right) :
    ContinuousOn state (Icc left right) := by
  have primitive := intervalIntegral.continuousOn_primitive_interval' trace.integrable (left_mem_uIcc (a := left) (b := right))
  rw [uIcc_of_le trace.ordered] at primitive
  exact (continuousOn_const.add primitive).congr (fun time member => trace.equation time member)

theorem Trace.increment {rate state : ℝ → ℝ} {left right start finish : ℝ} (trace : Trace rate state left right)
    (startInside : left ≤ start) (ordered : start ≤ finish) (finishInside : finish ≤ right) :
    state finish = state start + ∫ instant in start..finish, rate instant := by
  have before := integrableWithin trace.integrable le_rfl startInside (ordered.trans finishInside)
  have within := integrableWithin trace.integrable startInside ordered finishInside
  rw [trace.equation finish ⟨startInside.trans ordered, finishInside⟩,
    trace.equation start ⟨startInside, ordered.trans finishInside⟩,
    add_assoc, intervalIntegral.integral_add_adjacent_intervals before within]

theorem Trace.neg {rate state : ℝ → ℝ} {left right : ℝ} (trace : Trace rate state left right) :
    Trace (fun time => -rate time) (fun time => -state time) left right := by
  refine ⟨trace.ordered, trace.integrable.neg, ?_⟩
  intro time member
  rw [trace.equation time member, intervalIntegral.integral_neg]
  ring

theorem Trace.sub_affine {rate state : ℝ → ℝ} {left right : ℝ} (trace : Trace rate state left right)
    (initial slope : ℝ) : Trace (fun time => rate time - slope)
      (fun time => state time - (initial + slope * (time - left))) left right := by
  have constant : ∀ a b : ℝ, IntervalIntegrable (fun _ : ℝ => slope) volume a b := continuous_const.intervalIntegrable
  refine ⟨trace.ordered, trace.integrable.sub (constant _ _), ?_⟩
  intro time member
  have within := integrableWithin trace.integrable le_rfl member.1 member.2
  rw [trace.equation time member, intervalIntegral.integral_sub within (constant _ _), intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

private theorem Trace.upper_bound {rate state : ℝ → ℝ} {left right defect : ℝ} (trace : Trace rate state left right)
    (nonnegative : 0 ≤ defect)
    (controlled : ∀ᵐ time ∂volume.restrict (Ioo left right), 0 ≤ state time → rate time ≤ defect) :
    state right ≤ max 0 (state left) + defect * (right - left) := by
  by_cases positive : 0 < state right
  · let zeros := state ⁻¹' ({0} : Set ℝ) ∩ Icc left right
    have zeroAfter (time : ℝ) (inside : time ∈ Icc left right) (nonpositive : state time ≤ 0) :
        ∃ crossing ∈ zeros, time ≤ crossing := by
      have continuous := trace.continuousOn.mono (Icc_subset_Icc inside.1 (le_refl right))
      obtain ⟨crossing, member, exactZero⟩ := intermediate_value_Icc inside.2 continuous
        (show (0 : ℝ) ∈ Icc (state time) (state right) from ⟨nonpositive, positive.le⟩)
      exact ⟨crossing, ⟨exactZero, ⟨inside.1.trans member.1, member.2⟩⟩, member.1⟩
    have suffix : ∃ start ∈ Icc left right, state start ≤ max 0 (state left) ∧
        ∀ time ∈ Ioo start right, 0 ≤ state time := by
      by_cases nonempty : zeros.Nonempty
      · obtain ⟨zeroSet, closed, equal⟩ := continuousOn_iff_isClosed.mp trace.continuousOn {0} isClosed_singleton
        have compact : IsCompact zeros := by
          change IsCompact (state ⁻¹' ({0} : Set ℝ) ∩ Icc left right)
          rw [equal, Set.inter_comm]
          exact isCompact_Icc.inter_right closed
        obtain ⟨last, member, greatest⟩ := compact.exists_isGreatest nonempty
        have zero : state last = 0 := member.1
        refine ⟨last, member.2, zero ▸ le_max_left _ _, ?_⟩
        intro time later
        by_contra! negative
        obtain ⟨crossing, crosses, after⟩ := zeroAfter time ⟨member.2.1.trans later.1.le, later.2.le⟩ negative.le
        exact (not_lt_of_ge (greatest crosses)) (later.1.trans_le after)
      · refine ⟨left, ⟨le_rfl, trace.ordered⟩, le_max_right _ _, ?_⟩
        intro time inside
        by_contra! negative
        obtain ⟨crossing, crosses, _⟩ := zeroAfter time ⟨inside.1.le, inside.2.le⟩ negative.le
        exact nonempty ⟨crossing, crosses⟩
    obtain ⟨start, inside, atStart, afterStart⟩ := suffix
    have integrable := integrableWithin trace.integrable inside.1 inside.2 le_rfl
    have contained : Ioo start right ⊆ Ioo left right := fun _ member => ⟨inside.1.trans_lt member.1, member.2⟩
    have onSuffix : ∀ᵐ time ∂volume.restrict (Ioo start right), 0 ≤ state time → rate time ≤ defect :=
      ae_restrict_of_ae_restrict_of_subset contained controlled
    have compared : ∀ᵐ time ∂volume.restrict (Icc start right), rate time ≤ defect := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      filter_upwards [onSuffix, ae_restrict_mem measurableSet_Ioo] with time controlled member
      exact controlled (afterStart time member)
    have integralBound := intervalIntegral.integral_mono_ae_restrict inside.2 integrable
      ((continuous_const (y := defect)).intervalIntegrable start right) compared
    simp only [intervalIntegral.integral_const, smul_eq_mul] at integralBound
    rw [trace.increment inside.1 inside.2 le_rfl]
    have scale := mul_le_mul_of_nonneg_right (sub_le_sub_left inside.1 right) nonnegative
    rw [mul_comm (right - left) defect] at scale
    exact add_le_add atStart (integralBound.trans scale)
  · exact (le_of_not_gt positive).trans (add_nonneg (le_max_left _ _) (mul_nonneg nonnegative (sub_nonneg.mpr trace.ordered)))

/-- Inward drift adds no growth to the magnitude of a signed error. -/
theorem Trace.abs_growth {rate state : ℝ → ℝ} {left right defect : ℝ} (trace : Trace rate state left right)
    (nonnegative : 0 ≤ defect)
    (upper : ∀ᵐ time ∂volume.restrict (Ioo left right), 0 ≤ state time → rate time ≤ defect)
    (lower : ∀ᵐ time ∂volume.restrict (Ioo left right), state time ≤ 0 → -defect ≤ rate time) :
    |state right| ≤ |state left| + defect * (right - left) := by
  have plus := trace.upper_bound nonnegative upper
  have minus := trace.neg.upper_bound nonnegative (by
    filter_upwards [lower] with time controlled sign
    change 0 ≤ -state time at sign
    have bound := controlled (by linarith)
    linarith)
  apply abs_le.mpr
  constructor
  · apply neg_le.mp
    exact minus.trans (add_le_add_right (max_le (abs_nonneg _) (neg_le_abs _)) _)
  · exact plus.trans (add_le_add_right (max_le (abs_nonneg _) (le_abs_self _)) _)

end GeoLean.RiverFormation.R04.IntegralContraction

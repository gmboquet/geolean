import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Agreement with a reference uncertainty interval

Point error is measured in units of a positive observational half-width.
Interval agreement uses the length of the intersection divided by the
width of the smallest interval containing both ranges.
-/

namespace GeoLean.Statistics.IntervalAgreement

noncomputable def errorInHalfWidths (observation simulation halfWidth : ℝ) : ℝ :=
  |observation - simulation| / halfWidth

theorem error_le_one_iff (observation simulation halfWidth : ℝ) (h : 0 < halfWidth) :
    errorInHalfWidths observation simulation halfWidth ≤ 1 ↔
      observation - halfWidth ≤ simulation ∧ simulation ≤ observation + halfWidth := by
  rw [errorInHalfWidths, div_le_one h, abs_le]
  exact ⟨fun ⟨hl, hu⟩ => ⟨by linarith, by linarith⟩,
    fun ⟨hl, hu⟩ => ⟨by linarith, by linarith⟩⟩

theorem error_eq_multiple_iff (observation simulation halfWidth multiple : ℝ)
    (h : 0 < halfWidth) (hm : 0 ≤ multiple) :
    errorInHalfWidths observation simulation halfWidth = multiple ↔
      simulation = observation - multiple * halfWidth ∨
        simulation = observation + multiple * halfWidth := by
  have hmwidth := mul_nonneg hm h.le
  rw [errorInHalfWidths, div_eq_iff h.ne']
  rcases le_total simulation observation with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.2 hle)]
    constructor
    · exact fun he => Or.inl (by linarith)
    · rintro (he | he) <;> rw [he] at hle ⊢ <;> linarith
  · rw [abs_of_nonpos (sub_nonpos.2 hle)]
    constructor
    · exact fun he => Or.inr (by linarith)
    · rintro (he | he) <;> rw [he] at hle ⊢ <;> linarith

theorem error_invariant_under_positive_scale (observation simulation halfWidth gain : ℝ)
    (hg : 0 < gain) :
    errorInHalfWidths (gain * observation) (gain * simulation) (gain * halfWidth) =
      errorInHalfWidths observation simulation halfWidth := by
  rw [errorInHalfWidths, errorInHalfWidths, ← mul_sub, abs_mul, abs_of_pos hg,
    mul_div_mul_left _ _ hg.ne']

theorem error_abs_sub_le (observation simulation reference halfWidth tolerance : ℝ)
    (hwidth : 0 < halfWidth) (ht : |simulation - reference| ≤ tolerance) :
    |errorInHalfWidths observation simulation halfWidth -
      errorInHalfWidths observation reference halfWidth| ≤ tolerance / halfWidth := by
  rw [errorInHalfWidths, errorInHalfWidths, ← sub_div, abs_div, abs_of_pos hwidth,
    div_le_div_iff_of_pos_right hwidth]
  have h := abs_abs_sub_abs_le_abs_sub (observation - simulation) (observation - reference)
  rw [show observation - simulation - (observation - reference) =
    -(simulation - reference) by ring, abs_neg] at h
  exact h.trans ht

structure Range where
  lower : ℝ
  upper : ℝ
  ordered : lower ≤ upper

noncomputable def overlapLength (a b : Range) : ℝ :=
  max 0 (min a.upper b.upper - max a.lower b.lower)

noncomputable def spanLength (a b : Range) : ℝ :=
  max a.upper b.upper - min a.lower b.lower

noncomputable def agreement (a b : Range) : ℝ := overlapLength a b / spanLength a b

theorem agreement_between_zero_and_one (a b : Range) (h : 0 < spanLength a b) :
    0 ≤ agreement a b ∧ agreement a b ≤ 1 := by
  refine ⟨div_nonneg (le_max_left _ _) h.le, (div_le_one h).2 ?_⟩
  apply max_le h.le
  exact sub_le_sub ((min_le_left _ _).trans (le_max_left _ _))
    ((min_le_left _ _).trans (le_max_left _ _))

theorem agreement_eq_zero_iff (a b : Range) (h : 0 < spanLength a b) :
    agreement a b = 0 ↔ min a.upper b.upper ≤ max a.lower b.lower := by
  rw [agreement, div_eq_zero_iff, or_iff_left h.ne', overlapLength, max_eq_left_iff, sub_nonpos]

theorem agreement_eq_one_iff (a b : Range) (h : 0 < spanLength a b) :
    agreement a b = 1 ↔ a.lower = b.lower ∧ a.upper = b.upper := by
  rw [agreement, div_eq_iff h.ne', one_mul, overlapLength]
  constructor
  · intro he
    have hpositive : 0 < min a.upper b.upper - max a.lower b.lower := by
      by_contra! hnp
      rw [max_eq_left hnp] at he
      linarith
    rw [max_eq_right hpositive.le, spanLength] at he
    have hu : min a.upper b.upper = max a.upper b.upper := by
      linarith [min_le_left a.upper b.upper, le_max_left a.upper b.upper,
        min_le_left a.lower b.lower, le_max_left a.lower b.lower]
    have hl : min a.lower b.lower = max a.lower b.lower := by
      linarith [min_le_left a.upper b.upper, le_max_left a.upper b.upper,
        min_le_left a.lower b.lower, le_max_left a.lower b.lower]
    constructor
    · linarith [min_le_left a.lower b.lower, min_le_right a.lower b.lower,
        le_max_left a.lower b.lower, le_max_right a.lower b.lower]
    · linarith [min_le_left a.upper b.upper, min_le_right a.upper b.upper,
        le_max_left a.upper b.upper, le_max_right a.upper b.upper]
  · rintro ⟨hl, hu⟩
    simp [hl, hu, spanLength, sub_nonneg.2 b.ordered]

theorem agreement_of_containment (outer inner : Range)
    (hl : outer.lower ≤ inner.lower) (hu : inner.upper ≤ outer.upper) :
    agreement outer inner = (inner.upper - inner.lower) / (outer.upper - outer.lower) := by
  simp [agreement, overlapLength, spanLength, min_eq_left hl, min_eq_right hu,
    max_eq_right hl, max_eq_left hu, max_eq_right (sub_nonneg.2 inner.ordered)]

theorem agreement_decreases_of_strict_widening (outer inner widened : Range)
    (hl : outer.lower ≤ inner.lower) (hu : inner.upper ≤ outer.upper)
    (hl' : widened.lower ≤ outer.lower) (hu' : outer.upper ≤ widened.upper)
    (hi : inner.lower < inner.upper)
    (hwide : outer.upper - outer.lower < widened.upper - widened.lower) :
    agreement widened inner < agreement outer inner := by
  rw [agreement_of_containment widened inner (hl'.trans hl) (hu.trans hu'),
    agreement_of_containment outer inner hl hu]
  exact div_lt_div_of_pos_left (sub_pos.2 hi) (by linarith) hwide

end GeoLean.Statistics.IntervalAgreement

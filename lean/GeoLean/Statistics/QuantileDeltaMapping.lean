import GeoLean.Statistics.EmpiricalQuantile

/-!
# Pointwise quantile delta mapping

At a supplied probability level, the absolute or relative model change
is applied to the observation baseline. These pointwise identities
concern matched ranks. Order of the corrected values is a separate
condition. A trace or cap can change the preserved ratio.
-/

namespace GeoLean.Statistics.QuantileDeltaMapping

open Set

noncomputable section

def absolute (projected modeledHistory observedHistory : ℝ) : ℝ :=
  observedHistory + (projected - modeledHistory)

def relative (projected modeledHistory observedHistory : ℝ) : ℝ :=
  observedHistory * (projected / modeledHistory)

theorem absolute_change (projected modeledHistory observedHistory : ℝ) :
    absolute projected modeledHistory observedHistory - observedHistory =
      projected - modeledHistory := by
  simp [absolute]

theorem relative_change (projected modeledHistory observedHistory : ℝ)
    (hobs : observedHistory ≠ 0) :
    relative projected modeledHistory observedHistory / observedHistory = projected / modeledHistory := by
  unfold relative
  rw [mul_comm, mul_div_cancel_right₀ _ hobs]

theorem absolute_stationary (historical observed : ℝ) : absolute historical historical observed = observed := by
  simp [absolute]

theorem relative_stationary (historical observed : ℝ) (hh : historical ≠ 0) :
    relative historical historical observed = observed := by
  simp [relative, hh]

def capRelativeChange (projected modeledHistory cap capThreshold : ℝ) : ℝ :=
  if cap < projected / modeledHistory ∧ modeledHistory < capThreshold then cap else projected / modeledHistory

def applyTrace (trace corrected : ℝ) : ℝ :=
  if corrected < trace then 0 else corrected

theorem trace_capped_relative_eq (projected modeledHistory observedHistory cap capThreshold trace : ℝ)
    (hcap : ¬ (cap < projected / modeledHistory ∧ modeledHistory < capThreshold))
    (htrace : trace ≤ relative projected modeledHistory observedHistory) :
    applyTrace trace (observedHistory * capRelativeChange projected modeledHistory cap capThreshold) =
      relative projected modeledHistory observedHistory := by
  rw [capRelativeChange, if_neg hcap]
  change applyTrace trace (relative projected modeledHistory observedHistory) = _
  exact if_neg (not_lt.mpr htrace)

theorem absolute_can_reverse_levels :
    absolute 10 9 4 < absolute 9 1 2 := by norm_num [absolute]

theorem relative_can_reverse_levels :
    relative 10 9 4 < relative 9 1 2 := by norm_num [relative]

def typeSeven {I : Type*} [Fintype I] [Nonempty I] (sample : I → ℝ) (level : Icc (0 : ℝ) 1) : ℝ :=
  Classical.choose (EmpiricalQuantile.existsUnique_typeSevenQuantile sample level.2.1 level.2.2)

theorem typeSeven_spec {I : Type*} [Fintype I] [Nonempty I] (sample : I → ℝ) (level : Icc (0 : ℝ) 1) :
    EmpiricalQuantile.IsTypeSevenQuantile sample level (typeSeven sample level) :=
  (Classical.choose_spec (EmpiricalQuantile.existsUnique_typeSevenQuantile sample level.2.1 level.2.2)).1

theorem typeSeven_abs_sub_le {I : Type*} [Fintype I] [Nonempty I] (sample reference : I → ℝ)
    (level : Icc (0 : ℝ) 1) {ε : ℝ} (h : ∀ i, |sample i - reference i| ≤ ε) :
    |typeSeven sample level - typeSeven reference level| ≤ ε :=
  EmpiricalQuantile.typeSevenQuantile_abs_sub_le level.2.1 (typeSeven_spec sample level)
    (typeSeven_spec reference level) h

end

end GeoLean.Statistics.QuantileDeltaMapping

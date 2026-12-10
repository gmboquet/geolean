import Mathlib.Data.List.MinMax
import Mathlib.Tactic

/-! # A running cumulative maximum and the terminal sum -/

namespace GeoLean.Statistics.PrefixCumulative

def prefixTotals [AddMonoid α] (samples : List α) : List α :=
  (List.range' 1 samples.length).map fun length => (samples.take length).sum

def maxRunningTotal [AddMonoid α] [Max α] (samples : List α) : Option α :=
  (prefixTotals samples).max?

theorem mem_prefixTotals_iff [AddMonoid α] (samples : List α) (total : α) :
    total ∈ prefixTotals samples ↔
      ∃ n, 0 < n ∧ n ≤ samples.length ∧ (samples.take n).sum = total := by
  simp only [prefixTotals, List.mem_map, List.mem_range', one_mul]
  constructor
  · rintro ⟨n, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨1 + i, by omega, by omega, rfl⟩
  · rintro ⟨n, hn, hlength, rfl⟩
    exact ⟨n, ⟨n - 1, by omega, by omega⟩, rfl⟩

/-- The peak running total is the full sum exactly when every suffix
following a nonempty prefix has nonnegative sum. -/
theorem max_running_eq_sum_iff [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]
    (samples : List α) (hne : samples ≠ []) :
    maxRunningTotal samples = some samples.sum ↔
      ∀ n, 0 < n → n ≤ samples.length → 0 ≤ (samples.drop n).sum := by
  have hlast : samples.sum ∈ prefixTotals samples := by
    apply (mem_prefixTotals_iff _ _).2
    exact ⟨samples.length, List.length_pos_iff.mpr hne, le_rfl, by simp⟩
  have hsplit (n : Nat) : (samples.take n).sum + (samples.drop n).sum = samples.sum := by
    rw [← List.sum_append, List.take_append_drop]
  letI : Std.LawfulOrderMax α := .of_max_le_iff (fun _ _ _ => max_le_iff) max_choice
  rw [maxRunningTotal, List.max?_eq_some_iff]
  constructor
  · intro h n hn hlength
    have hle := h.2 _ ((mem_prefixTotals_iff _ _).2 ⟨n, hn, hlength, rfl⟩)
    rw [← hsplit n] at hle
    exact (add_le_add_iff_left (samples.take n).sum).1 (by simpa using hle)
  · intro h
    refine ⟨hlast, ?_⟩
    intro total hm
    obtain ⟨n, hn, hlength, rfl⟩ := (mem_prefixTotals_iff _ _).1 hm
    rw [← hsplit n]
    exact le_add_of_nonneg_right (h n hn hlength)

theorem max_running_eq_sum_of_nonnegative [AddCommGroup α] [LinearOrder α]
    [IsOrderedAddMonoid α] (samples : List α) (hne : samples ≠ [])
    (h : ∀ value ∈ samples, 0 ≤ value) : maxRunningTotal samples = some samples.sum := by
  apply (max_running_eq_sum_iff samples hne).2
  intro n _ _
  exact List.sum_nonneg (fun value hv => h value ((List.drop_sublist n samples).subset hv))

end GeoLean.Statistics.PrefixCumulative

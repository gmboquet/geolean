import GeoLean.Numerics.ClippedIntegralBudget
import GeoLean.Numerics.ConservativeSubcellAverage

/-! # Signed residuals under a shared clock translation

An exact constant comparator on a source cell shifts the pointwise rate,
complete-cell integral, and complement-clipped integral on that cell.
With a finite partition at the same clock offset, summing the signed
pieces gives the physical mean minus the exact piecewise constant mean.
-/

namespace GeoLean.Numerics.TranslatedSupportResidual

open MeasureTheory Set
open scoped ENNReal BigOperators Function

/-- Subtraction of a constant rate on an interval subtracts exactly its volume. -/
theorem interval_integral_sub_constant (rate : ℝ → ℝ) {a b : ℝ}
    (integrable : IntervalIntegrable rate volume a b) (comparator : ℝ) :
    (∫ t in a..b, rate t - comparator) =
      (∫ t in a..b, rate t) - (b - a) * comparator := by
  rw [intervalIntegral.integral_sub (g := fun _ : ℝ => comparator) integrable
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]

/-- The same exact comparator shifts both independent source-cell constraints. -/
theorem subtract_constant_cell_controls (rate : ℝ → ℝ)
    {a b lower upper wholeLow wholeHigh : ℝ}
    (integrable : IntervalIntegrable rate volume a b)
    (uniform : ∀ t ∈ Icc a b, lower ≤ rate t ∧ rate t ≤ upper)
    (whole : wholeLow ≤ (∫ t in a..b, rate t) ∧ (∫ t in a..b, rate t) ≤ wholeHigh)
    (comparator : ℝ) :
    (∀ t ∈ Icc a b, lower - comparator ≤ rate t - comparator ∧
        rate t - comparator ≤ upper - comparator) ∧
      wholeLow - (b - a) * comparator ≤ (∫ t in a..b, rate t - comparator) ∧
        (∫ t in a..b, rate t - comparator) ≤ wholeHigh - (b - a) * comparator := by
  refine ⟨fun t ht => ⟨sub_le_sub_right (uniform t ht).1 _, sub_le_sub_right (uniform t ht).2 _⟩, ?_⟩
  rw [interval_integral_sub_constant rate integrable comparator]
  exact ⟨sub_le_sub_right whole.1 _, sub_le_sub_right whole.2 _⟩

private theorem max_sub_right_eq (a b c : ℝ) : max (a - c) (b - c) = max a b - c := by
  rcases le_total a b with h | h
  · rw [max_eq_right (sub_le_sub_right h c), max_eq_right h]
  · rw [max_eq_left (sub_le_sub_right h c), max_eq_left h]

private theorem min_sub_right_eq (a b c : ℝ) : min (a - c) (b - c) = min a b - c := by
  rcases le_total a b with h | h
  · rw [min_eq_left (sub_le_sub_right h c), min_eq_left h]
  · rw [min_eq_right (sub_le_sub_right h c), min_eq_right h]

/-- The two clipped endpoints translate by selected duration times the
comparator. The complete-cell integral translates by the whole-cell duration. -/
theorem clipped_bounds_translate (duration elapsed lower upper wholeLow wholeHigh comparator : ℝ) :
    max (elapsed * (lower - comparator))
        ((wholeLow - duration * comparator) - (duration - elapsed) * (upper - comparator)) =
      max (elapsed * lower) (wholeLow - (duration - elapsed) * upper) - elapsed * comparator ∧
    min (elapsed * (upper - comparator))
        ((wholeHigh - duration * comparator) - (duration - elapsed) * (lower - comparator)) =
      min (elapsed * upper) (wholeHigh - (duration - elapsed) * lower) - elapsed * comparator := by
  constructor
  · rw [show elapsed * (lower - comparator) =
          elapsed * lower - elapsed * comparator by ring,
        show (wholeLow - duration * comparator) - (duration - elapsed) * (upper - comparator) =
          (wholeLow - (duration - elapsed) * upper) - elapsed * comparator by ring]
    exact max_sub_right_eq _ _ _
  · rw [show elapsed * (upper - comparator) =
          elapsed * upper - elapsed * comparator by ring,
        show (wholeHigh - duration * comparator) - (duration - elapsed) * (lower - comparator) =
          (wholeHigh - (duration - elapsed) * lower) - elapsed * comparator by ring]
    exact min_sub_right_eq _ _ _

/-- The same physical subwindow satisfies the shifted direct and complement bounds. -/
theorem clipped_residual_enclosure (rate : ℝ → ℝ)
    {a b start stop lower upper wholeLow wholeHigh : ℝ}
    (before : a ≤ start) (during : start ≤ stop) (after : stop ≤ b)
    (pre : IntervalIntegrable rate volume a start)
    (kept : IntervalIntegrable rate volume start stop)
    (post : IntervalIntegrable rate volume stop b)
    (uniform : ∀ t ∈ Icc a b, lower ≤ rate t ∧ rate t ≤ upper)
    (whole : wholeLow ≤ (∫ t in a..b, rate t) ∧ (∫ t in a..b, rate t) ≤ wholeHigh)
    (comparator : ℝ) :
    let elapsed := stop - start
    let duration := b - a
    max (elapsed * (lower - comparator))
        ((wholeLow - duration * comparator) - (duration - elapsed) * (upper - comparator)) ≤
      (∫ t in start..stop, rate t - comparator) ∧
    (∫ t in start..stop, rate t - comparator) ≤
      min (elapsed * (upper - comparator))
        ((wholeHigh - duration * comparator) - (duration - elapsed) * (lower - comparator)) := by
  dsimp only
  have physical := ClippedIntegralBudget.clipped_integral_bounds rate before during after pre kept post uniform whole
  have translated := clipped_bounds_translate (b - a) (stop - start) lower upper wholeLow wholeHigh comparator
  rw [translated.1, translated.2, interval_integral_sub_constant rate kept comparator]
  exact ⟨sub_le_sub_right physical.1 _, sub_le_sub_right physical.2 _⟩

/-- On a cell with positive rate width, the two overlap lengths where the
complement starts to control do not change under exact rate subtraction. -/
theorem clipping_switch_lengths_unchanged (duration lower upper wholeLow wholeHigh comparator : ℝ)
    (_width : lower < upper) :
    (duration * (upper - comparator) - (wholeLow - duration * comparator)) /
        ((upper - comparator) - (lower - comparator)) = (duration * upper - wholeLow) / (upper - lower) ∧
    ((wholeHigh - duration * comparator) - duration * (lower - comparator)) /
        ((upper - comparator) - (lower - comparator)) = (wholeHigh - duration * lower) / (upper - lower) := by
  rw [show (upper - comparator) - (lower - comparator) = upper - lower by ring,
      show duration * (upper - comparator) - (wholeLow - duration * comparator) =
        duration * upper - wholeLow by ring,
      show (wholeHigh - duration * comparator) - duration * (lower - comparator) =
        wholeHigh - duration * lower by ring]
  exact ⟨rfl, rfl⟩

private theorem set_integral_sub_constant {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {part : Set X} {rate : X → ℝ} (integrable : IntegrableOn rate part μ)
    (finite : μ part ≠ ∞) (comparator : ℝ) :
    (∫ t in part, rate t - comparator ∂μ) =
      (∫ t in part, rate t ∂μ) - μ.real part * comparator := by
  have const : IntegrableOn (fun _ : X => comparator) part μ := integrableOn_const finite
  rw [integral_sub integrable const, setIntegral_const, smul_eq_mul]

/-- The same shift preserves almost-everywhere rate bounds on measured
supports. A shared cell edge need not carry both representative values. -/
theorem subtract_constant_measured_cell_controls {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {cell : Set X} {rate : X → ℝ} {lower upper wholeLow wholeHigh : ℝ}
    (integrable : IntegrableOn rate cell μ) (finite : μ cell ≠ ∞)
    (uniform : ∀ᵐ t ∂μ.restrict cell, lower ≤ rate t ∧ rate t ≤ upper)
    (whole : wholeLow ≤ (∫ t in cell, rate t ∂μ) ∧ (∫ t in cell, rate t ∂μ) ≤ wholeHigh)
    (comparator : ℝ) :
    (∀ᵐ t ∂μ.restrict cell, lower - comparator ≤ rate t - comparator ∧
        rate t - comparator ≤ upper - comparator) ∧
      wholeLow - μ.real cell * comparator ≤ (∫ t in cell, rate t - comparator ∂μ) ∧
        (∫ t in cell, rate t - comparator ∂μ) ≤ wholeHigh - μ.real cell * comparator := by
  constructor
  · filter_upwards [uniform] with t ht
    exact ⟨sub_le_sub_right ht.1 _, sub_le_sub_right ht.2 _⟩
  · rw [set_integral_sub_constant integrable finite comparator]
    exact ⟨sub_le_sub_right whole.1 _, sub_le_sub_right whole.2 _⟩

/-- With exact coverage, the sum of signed contributions from one translated
window is the physical mean minus the issued mean on that same window.
The issued mean is the sum of known rates times their selected durations,
divided by the same positive window duration. -/
theorem same_translated_window_residual_mean {ι : Type*} (indices : Finset ι)
    (rate : ℝ → ℝ) (comparator : ι → ℝ) (pieces : ι → Set ℝ)
    {start stop : ℝ} (positive : start < stop) (shift : ℝ)
    (coverage : Ioc (start + shift) (stop + shift) = ⋃ i ∈ indices, pieces i)
    (disjoint : Set.Pairwise (↑indices) (Disjoint on pieces))
    (measurable : ∀ i ∈ indices, MeasurableSet (pieces i))
    (finite : ∀ i ∈ indices, volume (pieces i) ≠ ∞)
    (integrable : ∀ i ∈ indices, IntegrableOn rate (pieces i) volume) :
    (∑ i ∈ indices, ∫ t in pieces i, (rate t - comparator i)) / (stop - start) =
      (∫ t in (start + shift)..(stop + shift), rate t) / (stop - start) -
        (∑ i ∈ indices, volume.real (pieces i) * comparator i) / (stop - start) := by
  have physical : (∫ t in (start + shift)..(stop + shift), rate t) =
      ∑ i ∈ indices, ∫ t in pieces i, rate t := by
    rw [intervalIntegral.integral_of_le (add_le_add_right positive.le shift), coverage]
    exact integral_biUnion_finset indices measurable disjoint integrable
  have signed : (∑ i ∈ indices, ∫ t in pieces i, (rate t - comparator i)) =
      (∑ i ∈ indices, ∫ t in pieces i, rate t) -
        ∑ i ∈ indices, volume.real (pieces i) * comparator i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i hi => set_integral_sub_constant (integrable i hi) (finite i hi) (comparator i))
  rw [signed, physical, sub_div]

#print axioms interval_integral_sub_constant
#print axioms subtract_constant_cell_controls
#print axioms clipped_bounds_translate
#print axioms clipped_residual_enclosure
#print axioms clipping_switch_lengths_unchanged
#print axioms subtract_constant_measured_cell_controls
#print axioms same_translated_window_residual_mean

end GeoLean.Numerics.TranslatedSupportResidual

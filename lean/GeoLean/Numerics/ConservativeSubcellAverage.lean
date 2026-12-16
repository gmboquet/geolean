import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-!
# Conservative mean from bounded donor cells

A donor cell supplies its mean and a separate spatial variation bound.
The residual relative to the true donor mean integrates to zero on the
whole donor. The part inside a receiver therefore has the same absolute
residual integral as its complement in the donor. Taking the smaller
area gives the exact allowance used by conservative partial-cell
overlap remapping.
-/

namespace GeoLean.Numerics.ConservativeSubcellAverage

open MeasureTheory Set
open scoped ENNReal BigOperators Function

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {donor part : Set X} {f : X → ℝ} {mean deviation lower upper : ℝ}

/-- A centered residual can be bounded using either side of the cut. -/
theorem centered_overlap_bound
    (included : part ⊆ donor) (measurable : MeasurableSet part) (finite : μ donor ≠ ∞)
    (integrable : IntegrableOn f donor μ) (centered : ∫ x in donor, f x ∂μ = 0)
    (nonnegative : 0 ≤ deviation) (variation : ∀ᵐ x ∂μ.restrict donor, ‖f x‖ ≤ deviation) :
    ‖∫ x in part, f x ∂μ‖ ≤ deviation * min (μ.real part) (μ.real donor - μ.real part) := by
  have leftFinite := measure_ne_top_of_subset included finite
  have restFinite : μ (donor \ part) ≠ ∞ := measure_ne_top_of_subset diff_subset finite
  have leftVariation : ∀ᵐ x ∂μ.restrict part, ‖f x‖ ≤ deviation :=
    ae_mono (Measure.restrict_mono included le_rfl) variation
  have restVariation : ∀ᵐ x ∂μ.restrict (donor \ part), ‖f x‖ ≤ deviation :=
    ae_mono (Measure.restrict_mono diff_subset le_rfl) variation
  have leftBound := norm_setIntegral_le_of_norm_le_const_ae leftFinite.lt_top leftVariation
  have restBound := norm_setIntegral_le_of_norm_le_const_ae restFinite.lt_top restVariation
  have cancellation : (∫ x in donor \ part, f x ∂μ) = -(∫ x in part, f x ∂μ) := by
    rw [integral_diff measurable integrable included, centered, zero_sub]
  rw [cancellation, norm_neg, measureReal_diff included measurable finite] at restBound
  rw [mul_min_of_nonneg _ _ nonnegative]
  exact le_min leftBound restBound

/-- A part with exactly the whole donor's area can use its integral without
any subcell variation hypothesis. -/
theorem full_area_overlap_exact
    (included : part ⊆ donor) (measurable : MeasurableSet part) (finite : μ donor ≠ ∞)
    (integrable : IntegrableOn f donor μ) (equalArea : μ.real part = μ.real donor) :
    (∫ x in part, f x ∂μ) = ∫ x in donor, f x ∂μ := by
  have restFinite : μ (donor \ part) ≠ ∞ := measure_ne_top_of_subset diff_subset finite
  have nullRest : μ (donor \ part) = 0 := by
    apply (measureReal_eq_zero_iff restFinite).mp
    rw [measureReal_diff included measurable finite, equalArea, sub_self]
  have complement := integral_diff measurable integrable included
  rw [setIntegral_measure_zero f nullRest] at complement
  linarith only [complement]

/-- Combine the supplied donor mean band with the complement-limited
subcell error, without a sign or covariance assumption. -/
theorem overlap_integral_enclosure
    (included : part ⊆ donor) (measurable : MeasurableSet part) (finite : μ donor ≠ ∞)
    (integrable : IntegrableOn f donor μ) (exactMean : ∫ x in donor, f x ∂μ = μ.real donor * mean)
    (low : lower ≤ mean) (high : mean ≤ upper) (nonnegative : 0 ≤ deviation)
    (variation : ∀ᵐ x ∂μ.restrict donor, ‖f x - mean‖ ≤ deviation) :
    let area := μ.real part
    let radius := deviation * min area (μ.real donor - area)
    area * lower - radius ≤ (∫ x in part, f x ∂μ) ∧
      (∫ x in part, f x ∂μ) ≤ area * upper + radius := by
  have constant : IntegrableOn (fun _ : X => mean) donor μ := integrableOn_const finite
  have centered : ∫ x in donor, (f x - mean) ∂μ = 0 := by
    rw [integral_sub integrable constant, exactMean, setIntegral_const, smul_eq_mul, sub_self]
  have bound := centered_overlap_bound included measurable finite (integrable.sub constant)
    centered nonnegative variation
  rw [integral_sub (integrable.mono_set included) (constant.mono_set included),
    setIntegral_const, smul_eq_mul, Real.norm_eq_abs] at bound
  have interval := abs_le.mp bound
  have areaNonnegative := measureReal_nonneg (μ := μ) (s := part)
  have below := mul_le_mul_of_nonneg_left low areaNonnegative
  have above := mul_le_mul_of_nonneg_left high areaNonnegative
  exact ⟨by linarith only [interval.1, below], by linarith only [interval.2, above]⟩

/-- Aggregate the enclosed contributions of a complete measured receiver
partition and divide by the same positive receiver area on both sides. -/
theorem partition_mean_enclosure {ι : Type*} (indices : Finset ι)
    (receiver : Set X) (pieces : ι → Set X) (lo hi : ι → ℝ)
    (coverage : receiver = ⋃ i ∈ indices, pieces i)
    (disjoint : Set.Pairwise (↑indices) (Disjoint on pieces))
    (measurable : ∀ i ∈ indices, MeasurableSet (pieces i))
    (integrable : ∀ i ∈ indices, IntegrableOn f (pieces i) μ)
    (positiveArea : 0 < μ.real receiver)
    (cells : ∀ i ∈ indices, lo i ≤ (∫ x in pieces i, f x ∂μ) ∧
      (∫ x in pieces i, f x ∂μ) ≤ hi i) :
    (∑ i ∈ indices, lo i) / μ.real receiver ≤ (∫ x in receiver, f x ∂μ) / μ.real receiver ∧
      (∫ x in receiver, f x ∂μ) / μ.real receiver ≤ (∑ i ∈ indices, hi i) / μ.real receiver := by
  have integralSum : (∫ x in receiver, f x ∂μ) = ∑ i ∈ indices, ∫ x in pieces i, f x ∂μ := by
    rw [coverage]
    exact integral_biUnion_finset indices measurable disjoint integrable
  rw [integralSum]
  exact ⟨div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i hi => (cells i hi).1)) positiveArea.le,
    div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i hi => (cells i hi).2)) positiveArea.le⟩

end GeoLean.Numerics.ConservativeSubcellAverage

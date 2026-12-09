import Mathlib.Tactic

/-!
# Source-conditional bounds for twelve-month seasonality indices

Chave et al., *Regional and seasonal patterns of litterfall in tropical South
America*, physical PDF page 6 (printed page 48), equations (1)--(4), form
resultant vectors from twelve monthly values and polar unit directions. The
litterfall index divides the norm of a mean resultant by mean litterfall;
the rainfall index divides the norm of a summed resultant by summed rainfall.

The theorem below is the common mathematical part: nonnegative monthly values
and unit directions imply an index in [0, 1]. It does not prove that the
observations, digitized figures, angles, units, or empirical conclusions in
the paper satisfy those premises. No field equation is claimed here.
-/

namespace GeoLean.Statistics.LitterfallSeasonality

open Finset

noncomputable def resultant
    (monthly : Fin 12 → ℝ) (direction : Fin 12 → ℂ) : ℂ :=
  ∑ i, monthly i • direction i

noncomputable def total (monthly : Fin 12 → ℝ) : ℝ :=
  ∑ i, monthly i

noncomputable def index
    (monthly : Fin 12 → ℝ) (direction : Fin 12 → ℂ) : ℝ :=
  ‖resultant monthly direction‖ / total monthly

noncomputable def meanIndex
    (monthly : Fin 12 → ℝ) (direction : Fin 12 → ℂ) : ℝ :=
  ‖(1 / 12 : ℝ) • resultant monthly direction‖ /
    (total monthly / 12)

noncomputable def monthAngle (i : Fin 12) : ℝ :=
  (i.val : ℝ) * Real.pi / 6

noncomputable def polarDirection (i : Fin 12) : ℂ :=
  Complex.exp (Complex.ofReal (monthAngle i) * Complex.I)

theorem polarDirection_eq_cos_sin (i : Fin 12) :
    polarDirection i =
      Complex.cos (monthAngle i) + Complex.sin (monthAngle i) * Complex.I := by
  unfold polarDirection
  rw [Complex.exp_mul_I]

theorem polarDirection_unit (i : Fin 12) :
    ‖polarDirection i‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I (monthAngle i)

/-- Source Eq. (1) and Eq. (4) use real cosine and sine components.
This bridges the complex-vector implementation to the printed coordinates. -/
theorem resultant_components (monthly : Fin 12 → ℝ) :
    (resultant monthly polarDirection).re =
        ∑ i, monthly i * Real.cos (monthAngle i) ∧
      (resultant monthly polarDirection).im =
        ∑ i, monthly i * Real.sin (monthAngle i) := by
  constructor
  · simp [resultant, polarDirection]
  · simp [resultant, polarDirection]

/-- The `1/12` in litterfall Eq. (1) produces precisely the source's
mean-vector coordinates. -/
theorem litterfall_mean_components (monthly : Fin 12 → ℝ) :
    ((1 / 12 : ℝ) • resultant monthly polarDirection).re =
        (∑ i, monthly i * Real.cos (monthAngle i)) / 12 ∧
      ((1 / 12 : ℝ) • resultant monthly polarDirection).im =
        (∑ i, monthly i * Real.sin (monthAngle i)) / 12 := by
  obtain ⟨hre, him⟩ := resultant_components monthly
  constructor
  · simp [hre, div_eq_mul_inv, mul_comm]
  · simp [him, div_eq_mul_inv, mul_comm]

theorem resultant_norm_le_total
    (monthly : Fin 12 → ℝ) (direction : Fin 12 → ℂ)
    (monthlyNonnegative : ∀ i, 0 ≤ monthly i)
    (unitDirection : ∀ i, ‖direction i‖ = 1) :
    ‖resultant monthly direction‖ ≤ total monthly := by
  unfold resultant total
  calc
    ‖∑ i, monthly i • direction i‖ ≤
        ∑ i, ‖monthly i • direction i‖ := norm_sum_le _ _
    _ = ∑ i, monthly i := by
      apply sum_congr rfl
      intro i _
      rw [norm_smul, unitDirection i, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (monthlyNonnegative i)]

theorem index_nonnegative
    (monthly : Fin 12 → ℝ) (direction : Fin 12 → ℂ)
    (totalPositive : 0 < total monthly) :
    0 ≤ index monthly direction := by
  unfold index
  positivity

theorem index_at_most_one
    (monthly : Fin 12 → ℝ) (direction : Fin 12 → ℂ)
    (monthlyNonnegative : ∀ i, 0 ≤ monthly i)
    (unitDirection : ∀ i, ‖direction i‖ = 1)
    (totalPositive : 0 < total monthly) :
    index monthly direction ≤ 1 := by
  unfold index
  exact (div_le_one totalPositive).2
    (resultant_norm_le_total monthly direction monthlyNonnegative unitDirection)

theorem meanIndex_eq_index
    (monthly : Fin 12 → ℝ) (direction : Fin 12 → ℂ)
    (totalNonzero : total monthly ≠ 0) :
    meanIndex monthly direction = index monthly direction := by
  unfold meanIndex index
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12)]
  field_simp [totalNonzero]

theorem litterfall_mean_index_in_unit_interval
    (monthly : Fin 12 → ℝ)
    (monthlyNonnegative : ∀ i, 0 ≤ monthly i)
    (totalPositive : 0 < total monthly) :
    0 ≤ meanIndex monthly polarDirection ∧
      meanIndex monthly polarDirection ≤ 1 := by
  rw [meanIndex_eq_index monthly polarDirection (ne_of_gt totalPositive)]
  exact ⟨index_nonnegative monthly polarDirection totalPositive,
    index_at_most_one monthly polarDirection monthlyNonnegative
      polarDirection_unit totalPositive⟩

theorem rainfall_sum_index_in_unit_interval
    (monthly : Fin 12 → ℝ)
    (monthlyNonnegative : ∀ i, 0 ≤ monthly i)
    (totalPositive : 0 < total monthly) :
    0 ≤ index monthly polarDirection ∧
      index monthly polarDirection ≤ 1 := by
  exact ⟨index_nonnegative monthly polarDirection totalPositive,
    index_at_most_one monthly polarDirection monthlyNonnegative
      polarDirection_unit totalPositive⟩

#print axioms resultant_norm_le_total
#print axioms index_nonnegative
#print axioms index_at_most_one
#print axioms meanIndex_eq_index
#print axioms polarDirection_unit
#print axioms polarDirection_eq_cos_sin
#print axioms resultant_components
#print axioms litterfall_mean_components
#print axioms litterfall_mean_index_in_unit_interval
#print axioms rainfall_sum_index_in_unit_interval

end GeoLean.Statistics.LitterfallSeasonality

import GeoLean.Statistics.NeighborhoodTaper
import GeoLean.Statistics.WeightedFiniteLaw

/-!
# Scheuerer and Hamill (2015), neighborhood predictors

Each member of a forecast cell receives the cell's quadratic-taper
weight divided by the ensemble size. The adjusted forecasts are
supplied inputs to Eqs. (3)–(6).
-/

namespace GeoLean.Statistics.ScheuererHamill2015Neighborhood

open MeasureTheory Set
open NeighborhoodTaper (weight weight_nonneg)
open ContinuousRankedProbabilityScore (distance)

variable {Cell Member : Type*} [Fintype Cell] [Fintype Member]

noncomputable section

def memberWeight (r : ℝ) (d : Cell → ℝ) (jm : Member × Cell) : ℝ :=
  weight r d jm.2 / Fintype.card Member

def forecastLaw (r : ℝ) (d : Cell → ℝ) (f : Cell → Member → ℝ) : Measure ℝ :=
  WeightedFiniteLaw.law (memberWeight r d) (fun p => f p.2 p.1)

/-- Equation (3), the weighted fraction of strictly positive forecasts. -/
def occurrence (r : ℝ) (d : Cell → ℝ) (f : Cell → Member → ℝ) : ℝ :=
  (∑ j, ∑ x, weight r d x * (if 0 < f x j then 1 else 0)) / Fintype.card Member

/-- The weighted mean used for precipitation in Eq. (4) and precipitable water in Eq. (5). -/
def neighborhoodMean (r : ℝ) (d : Cell → ℝ) (f : Cell → Member → ℝ) : ℝ :=
  (∑ j, ∑ x, weight r d x * f x j) / Fintype.card Member

/-- Equation (6), the weighted ordered-pair mean absolute difference. -/
def meanDifference (r : ℝ) (d : Cell → ℝ) (f : Cell → Member → ℝ) : ℝ :=
  (∑ j, ∑ l, ∑ x, ∑ z, weight r d x * weight r d z * |f x j - f z l|) /
    (Fintype.card Member : ℝ) ^ 2

theorem memberWeight_nonneg (r : ℝ) (d : Cell → ℝ) (jm : Member × Cell) :
    0 ≤ memberWeight r d jm :=
  div_nonneg (weight_nonneg r d jm.2) (Nat.cast_nonneg _)

theorem memberWeight_sum [Nonempty Member] (r : ℝ) (d : Cell → ℝ) (hr : 0 < r)
    (hclose : ∃ x, 0 ≤ d x ∧ d x < r) :
    ∑ p : Member × Cell, memberWeight r d p = 1 := by
  have hc : (Fintype.card Member : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Fintype.sum_prod_type, memberWeight, ← Finset.sum_div,
    NeighborhoodTaper.weight_sum r d hr hclose, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, div_self hc]

theorem forecast_probability [Nonempty Member] (r : ℝ) (d : Cell → ℝ) (hr : 0 < r)
    (hclose : ∃ x, 0 ≤ d x ∧ d x < r) (f : Cell → Member → ℝ) :
    IsProbabilityMeasure (forecastLaw r d f) :=
  WeightedFiniteLaw.probability (memberWeight r d) _ (memberWeight_nonneg r d)
    (memberWeight_sum r d hr hclose)

theorem equation_three (r : ℝ) (d : Cell → ℝ) (f : Cell → Member → ℝ) :
    (forecastLaw r d f).real (Ioi 0) = occurrence r d f := by
  rw [forecastLaw, WeightedFiniteLaw.positive_probability_eq_sum _ _ (memberWeight_nonneg r d),
    Fintype.sum_prod_type, occurrence, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  unfold memberWeight
  ring

theorem equations_four_five (r : ℝ) (d : Cell → ℝ) (f : Cell → Member → ℝ) :
    (∫ t, t ∂forecastLaw r d f) = neighborhoodMean r d f := by
  rw [forecastLaw, WeightedFiniteLaw.integral_eq_sum _ _ (memberWeight_nonneg r d),
    Fintype.sum_prod_type, neighborhoodMean, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  unfold memberWeight
  ring

theorem equation_six [Nonempty Member] (r : ℝ) (d : Cell → ℝ) (hr : 0 < r)
    (hclose : ∃ x, 0 ≤ d x ∧ d x < r) (f : Cell → Member → ℝ) :
    EnergyScore.pairExpectation distance (forecastLaw r d f) (forecastLaw r d f) =
      meanDifference r d f := by
  rw [forecastLaw, WeightedFiniteLaw.mean_abs_difference_eq_sum _ _ (memberWeight_nonneg r d)
    (memberWeight_sum r d hr hclose), meanDifference]
  simp_rw [Fintype.sum_prod_type, memberWeight]
  simp only [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro z _
  ring

theorem occurrence_mem_unitInterval [Nonempty Member] (r : ℝ) (d : Cell → ℝ) (hr : 0 < r)
    (hclose : ∃ x, 0 ≤ d x ∧ d x < r) (f : Cell → Member → ℝ) :
    occurrence r d f ∈ Icc (0 : ℝ) 1 := by
  letI := forecast_probability r d hr hclose f
  rw [← equation_three]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

theorem neighborhoodMean_nonneg (r : ℝ) (d : Cell → ℝ) (f : Cell → Member → ℝ)
    (hf : ∀ x j, 0 ≤ f x j) : 0 ≤ neighborhoodMean r d f := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun x _ =>
    mul_nonneg (weight_nonneg r d x) (hf x j)))

theorem meanDifference_nonneg (r : ℝ) (d : Cell → ℝ) (f : Cell → Member → ℝ) :
    0 ≤ meanDifference r d f := by
  apply div_nonneg _ (sq_nonneg _)
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun z _ =>
      mul_nonneg (mul_nonneg (weight_nonneg r d x) (weight_nonneg r d z)) (abs_nonneg _)))))

end

end GeoLean.Statistics.ScheuererHamill2015Neighborhood

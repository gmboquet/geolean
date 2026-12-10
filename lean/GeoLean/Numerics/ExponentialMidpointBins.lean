import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Exponential moments from finite probability bins

The estimate in a bin weights its midpoint value by the full bin mass.
A uniform mesh gives a multiplicative enclosure for the integral on the
covered interval. This enclosure uses exact bin masses and omits the
separate distribution tail.
-/

namespace GeoLean.Numerics.ExponentialMidpointBins

open MeasureTheory Set Finset

noncomputable section

private theorem integrableOn_bin (μ : Measure ℝ) [IsFiniteMeasure μ]
    (tilt a b : ℝ) (hq : 0 ≤ tilt) :
    IntegrableOn (fun x => Real.exp (tilt * x)) (Ioc a b) μ := by
  refine (integrable_const (Real.exp (tilt * b))).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem (μ := μ) measurableSet_Ioc] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 hq)

theorem bin_enclosure (μ : Measure ℝ) [IsFiniteMeasure μ] (tilt a b : ℝ) (hq : 0 ≤ tilt) :
    let midpointValue := Real.exp (tilt * ((a + b) / 2)) * μ.real (Ioc a b)
    Real.exp (-(tilt * (b - a) / 2)) * midpointValue ≤
      ∫ x in Ioc a b, Real.exp (tilt * x) ∂μ ∧
    (∫ x in Ioc a b, Real.exp (tilt * x) ∂μ) ≤
      Real.exp (tilt * (b - a) / 2) * midpointValue := by
  dsimp only
  have hi := integrableOn_bin μ tilt a b hq
  have hlo := setIntegral_mono_on (integrable_const (Real.exp (tilt * a))) hi measurableSet_Ioc
    (fun x (hx : x ∈ Ioc a b) => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.1.le hq))
  have hhi := setIntegral_mono_on hi (integrable_const (Real.exp (tilt * b))) measurableSet_Ioc
    (fun x (hx : x ∈ Ioc a b) => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 hq))
  simp only [setIntegral_const, smul_eq_mul] at hlo hhi
  simp only [← mul_assoc, ← Real.exp_add,
    show -(tilt * (b - a) / 2) + tilt * ((a + b) / 2) = tilt * a by ring,
    show tilt * (b - a) / 2 + tilt * ((a + b) / 2) = tilt * b by ring]
  exact ⟨by simpa [mul_comm] using hlo, by simpa [mul_comm] using hhi⟩

def midpointSum (μ : Measure ℝ) (tilt first step : ℝ) (bins : ℕ) : ℝ :=
  ∑ j ∈ range bins,
    Real.exp (tilt * (first + ((j : ℝ) + 1 / 2) * step)) *
      μ.real (Ioc (first + (j : ℝ) * step) (first + ((j : ℝ) + 1) * step))

theorem uniform_mesh_enclosure (μ : Measure ℝ) [IsFiniteMeasure μ] (tilt first step : ℝ)
    (bins : ℕ) (hq : 0 ≤ tilt) (hs : 0 ≤ step) :
    let target := ∫ x in Ioc first (first + (bins : ℝ) * step), Real.exp (tilt * x) ∂μ
    Real.exp (-(tilt * step / 2)) * midpointSum μ tilt first step bins ≤ target ∧
    target ≤ Real.exp (tilt * step / 2) * midpointSum μ tilt first step bins := by
  let grid := fun j : ℕ => first + (j : ℝ) * step
  have hmono : Monotone grid := by
    intro i j hij
    exact add_le_add_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hs) _
  have hinterval (j : ℕ) : IntervalIntegrable (fun x => Real.exp (tilt * x)) μ (grid j) (grid (j + 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (hmono (Nat.le_succ j))).2
      (integrableOn_bin μ tilt _ _ hq)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (n := bins) (a := grid) (fun j _ => hinterval j)
  simp_rw [intervalIntegral.integral_of_le (hmono (Nat.le_succ _))] at hsum
  rw [intervalIntegral.integral_of_le (hmono (Nat.zero_le bins))] at hsum
  have hzero : grid 0 = first := by simp [grid]
  rw [hzero] at hsum
  have hgrid (j : ℕ) : grid (j + 1) = first + ((j : ℝ) + 1) * step := by
    simp [grid]
  have hh (j : ℕ) := bin_enclosure μ tilt (grid j) (grid (j + 1)) hq
  have hbin (j : ℕ) := by
    simpa only [hgrid, grid, show first + ((j : ℝ) + 1) * step - (first + (j : ℝ) * step) = step by ring,
      show (first + (j : ℝ) * step + (first + ((j : ℝ) + 1) * step)) / 2 =
        first + ((j : ℝ) + 1 / 2) * step by ring] using hh j
  change _ ≤ (∫ x in Ioc first (grid bins), Real.exp (tilt * x) ∂μ) ∧
    (∫ x in Ioc first (grid bins), Real.exp (tilt * x) ∂μ) ≤ _
  rw [← hsum, midpointSum, mul_sum, mul_sum]
  refine ⟨sum_le_sum fun j _ => ?_, sum_le_sum fun j _ => ?_⟩
  · simpa only [hgrid, grid] using (hbin j).1
  · simpa only [hgrid, grid] using (hbin j).2

end

end GeoLean.Numerics.ExponentialMidpointBins

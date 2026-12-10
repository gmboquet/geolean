import GeoLean.Statistics.EmpiricalQuantile
import GeoLean.Statistics.GaussianMedianDeviation
import GeoLean.Statistics.IndependentResidualLaws

/-!
# Hodson (2022), residual laws and median calibration

Sections 3 and 4 describe separate assumptions on the prediction–observation
pair. Section 5.2 prints a prediction deviation from the observed median.
The normal scale calibration applies to a centered normal absolute deviation.
The finite example uses an odd sample, where the middle order statistic
avoids an even-sample interpolation convention.
-/

namespace GeoLean.Hydrology.Hodson2022ResidualScale

open MeasureTheory ProbabilityTheory
open GeoLean.Statistics.IndependentResidualLaws
open GeoLean.Statistics.EmpiricalQuantile (IsOrderStatistic orderStatistic_unique)
open scoped NNReal

noncomputable section

theorem section_three_gaussian_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {obs pred : Ω → ℝ} {μobs μpred : ℝ} {vobs vpred : ℝ≥0}
    (hp : Measurable pred) (hind : IndepFun obs pred P)
    (hobs : P.map obs = gaussianReal μobs vobs) (hpred : P.map pred = gaussianReal μpred vpred) :
    P.map (fun w => obs w - pred w) = gaussianReal (μobs - μpred) (vobs + vpred) :=
  gaussian_difference hp hind hobs hpred

theorem section_four_exponential_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {obs pred : Ω → ℝ} {r : ℝ}
    (ho : Measurable obs) (hp : Measurable pred) (hind : IndepFun obs pred P) (hr : 0 < r)
    (hobs : P.map obs = expMeasure r) (hpred : P.map pred = expMeasure r) (t : ℝ) :
    cdf (P.map (fun w => obs w - pred w)) t =
      if t ≤ 0 then Real.exp (r * t) / 2 else 1 - Real.exp (-(r * t)) / 2 := by
  rw [exponential_difference_of_independent ho hp hind hobs hpred, iid_exponential_difference_cdf r t hr]

theorem identical_draws_collapse_residual (law : Measure ℝ) [IsProbabilityMeasure law] :
    law.map (fun x : ℝ => x - x) = Measure.dirac 0 := by
  simp [Measure.map_const]

/-- The exact population calibration for a normal absolute deviation
from its own center. -/
theorem section_five_normal_mad_calibration (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    GeoLean.Statistics.GaussianMedianDeviation.calibration *
      GeoLean.Statistics.RealLawQuantile.quantile ((gaussianReal m v).map (fun z => |z - m|)) (1 / 2) =
      Real.sqrt v := GeoLean.Statistics.GaussianMedianDeviation.calibrated_mad_eq_stddev m v hv

/-- The finite convention used here chooses the lower middle order
statistic on an even sample. It is the unique middle value on odd samples. -/
def IsLowerMedian {Index : Type*} [Fintype Index] (values : Index → ℝ) (median : ℝ) : Prop :=
  IsOrderStatistic values ((Fintype.card Index - 1) / 2) median

theorem lower_median_existsUnique {Index : Type*} [Fintype Index] [Nonempty Index]
    (values : Index → ℝ) : ∃! m, IsLowerMedian values m := by
  have hrank := (Nat.div_le_self (Fintype.card Index - 1) 2).trans_lt
    (Nat.sub_lt Fintype.card_pos Nat.zero_lt_one)
  obtain ⟨m, hm⟩ := GeoLean.Statistics.EmpiricalQuantile.exists_orderStatistic values _ hrank
  exact ⟨m, hm, fun _ hy => orderStatistic_unique hy hm⟩

def PrintedEquation15 {Index : Type*} [Fintype Index] (observed predicted : Index → ℝ)
    (scale value : ℝ) : Prop :=
  ∃ center spread, IsLowerMedian observed center ∧
    IsLowerMedian (fun i => |predicted i - center|) spread ∧ value = scale * spread

private theorem fin_three_univ : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide

/-- With exact predictions on `(1,2,3)`, the printed expression remains
positive while the median absolute residual is zero. -/
theorem printed_equation15_exact_prediction (scale : ℝ) (hs : 0 < scale) :
    let observed : Fin 3 → ℝ := fun i => if i = 0 then 1 else if i = 1 then 2 else 3
    PrintedEquation15 observed observed scale scale ∧
      IsLowerMedian (fun i => |observed i - observed i|) 0 ∧
      0 < scale := by
  dsimp only
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  refine ⟨⟨2, 1, ?_, ?_, mul_one _ |>.symm⟩, ?_, hs⟩
  all_goals norm_num [IsLowerMedian, IsOrderStatistic, fin_three_univ, Finset.filter_insert,
    Finset.filter_singleton, Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
    h01, h02, h12, h02.symm, h12.symm]

end

end GeoLean.Hydrology.Hodson2022ResidualScale

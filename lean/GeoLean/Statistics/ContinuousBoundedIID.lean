import GeoLean.Statistics.Importance
import GeoLean.Statistics.UniformUnit
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! A continuous unit-interval reference for exact bounded-real source claims. -/
namespace GeoLean.Statistics.ContinuousBoundedIID

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval

noncomputable def law (n : ℕ) : Measure (Fin n → I) := Importance.samples UniformUnit.law n

instance (n : ℕ) : IsProbabilityMeasure (law n) := by unfold law; infer_instance

theorem uniform_mean : (∫ x : I, (x : ℝ) ∂UniformUnit.law) = 1 / 2 := by
  rw [UniformUnit.law, integral_subtype_comap measurableSet_Icc (fun x : ℝ => x), integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_id]
  norm_num

def ideal {n : ℕ} (i : Fin n) (sample : Fin n → I) : ℝ := sample i

theorem ideal_measurable {n : ℕ} (i : Fin n) : Measurable (ideal i) :=
  measurable_subtype_coe.comp (measurable_pi_apply i)

theorem ideal_independent (n : ℕ) : iIndepFun (fun i : Fin n => ideal i) (law n) :=
  iIndepFun_pi (μ := fun _ : Fin n => UniformUnit.law) (X := fun _ => Subtype.val)
    (fun _ => measurable_subtype_coe.aemeasurable)

theorem ideal_support {n : ℕ} (i : Fin n) (sample : Fin n → I) :
    ideal i sample ∈ Icc (0 : ℝ) 1 := (sample i).property

theorem ideal_expectation {n : ℕ} (i : Fin n) : (∫ sample, ideal i sample ∂law n) = 1 / 2 := by
  have preserving : MeasurePreserving (fun sample : Fin n → I => sample i) (law n) UniformUnit.law :=
    measurePreserving_eval _ i
  have mean := integral_map (μ := law n) preserving.measurable.aemeasurable
    (measurable_subtype_coe.aestronglyMeasurable (μ := (law n).map (fun sample => sample i)))
  rw [preserving.map_eq, uniform_mean] at mean
  exact mean.symm

theorem coordinate_no_atom {n : ℕ} (i : Fin n) (value : I) :
    law n {sample | sample i = value} = 0 := by
  have preserving : MeasurePreserving (fun sample : Fin n → I => sample i) (law n) UniformUnit.law :=
    measurePreserving_eval _ i
  have mass : (law n).map (fun sample => sample i) {value} = UniformUnit.law {value} :=
    congrArg (fun μ : Measure I => μ {value}) preserving.map_eq
  rw [Measure.map_apply preserving.measurable (measurableSet_singleton value), measure_singleton] at mass
  exact mass

noncomputable def observed {n : ℕ} (offset : ℝ) (i : Fin n) (sample : Fin n → I) : ℝ :=
  ideal i sample + offset

theorem observed_error {n : ℕ} {offset : ℝ} (nonnegative : 0 ≤ offset)
    (i : Fin n) (sample : Fin n → I) : |observed offset i sample - ideal i sample| = offset := by
  have difference : observed offset i sample - ideal i sample = offset := by
    unfold observed
    ring
  rw [difference, abs_of_nonneg nonnegative]

#print axioms uniform_mean
#print axioms ideal_measurable
#print axioms ideal_independent
#print axioms ideal_support
#print axioms ideal_expectation
#print axioms coordinate_no_atom
#print axioms observed_error

end GeoLean.Statistics.ContinuousBoundedIID

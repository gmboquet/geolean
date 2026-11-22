import GeoLean.Statistics.ContinuousBoundedIID
import GeoLean.Statistics.PredictableSequenceSource

/-! A continuous first observation with exact predictable future increments. -/
namespace GeoLean.Statistics.ContinuousPredictableSequence

open MeasureTheory ProbabilityTheory
open GeoLean.Scientific.Measures (Value)
open scoped NNReal unitInterval

def claim : SequentialPredictable.Claim := ⟨.difference {}, 1 / 4, 1 / 2, 2, 1 / 1000, 1 / 20⟩

/-- The original coordinate is observed at time zero and retained thereafter. -/
def information : Filtration ℕ (inferInstance : MeasurableSpace I) := ⊤

noncomputable def mean : Value claim.outputType ℝ := ⟨1 / 2⟩

noncomputable def ideal : ℕ → I → Value claim.outputType ℝ
  | 0, observation => ⟨(observation : ℝ)⟩
  | _ + 1, _ => mean

noncomputable def numerical (time : ℕ) (observation : I) : Value claim.outputType ℝ :=
  ⟨(ideal time observation).value + 1 / 1000⟩

noncomputable def proxy (time : ℕ) : ℝ≥0 := (1 / 4) * (1 / 2) ^ time

theorem exact_proxies (time : ℕ) : (proxy time : ℝ) = (claim.proxy time : ℝ) := by
  norm_num [proxy, claim, SequentialPredictable.Claim.proxy]

theorem initial_observation_is_distinct {first second : I} (different : first ≠ second) :
    (ideal 0 first).value ≠ (ideal 0 second).value :=
  fun same => different (Subtype.ext same)

theorem adapted : Adapted information (fun time observation => (ideal time observation).value - mean.value) := by
  intro time
  change StronglyMeasurable (fun observation : I => (ideal time observation).value - mean.value)
  cases time with
  | zero =>
    exact (measurable_subtype_coe.sub_const (1 / 2 : ℝ)).stronglyMeasurable
  | succ time =>
    simp only [ideal, sub_self]
    exact stronglyMeasurable_const

theorem initial_moment :
    HasSubgaussianMGF (fun observation => (ideal 0 observation).value - mean.value) (proxy 0) UniformUnit.law := by
  have bound := hasSubgaussianMGF_of_mem_Icc (μ := UniformUnit.law) (X := fun observation : I => (observation : ℝ))
    (a := 0) (b := 1) measurable_subtype_coe.aemeasurable
    (Filter.Eventually.of_forall fun observation => observation.property)
  have exactProxy : (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 = proxy 0 := by
    apply NNReal.eq
    norm_num [proxy, Real.norm_eq_abs]
  rw [ContinuousBoundedIID.uniform_mean, exactProxy] at bound
  exact bound

theorem later_moment (time : ℕ) :
    HasCondSubgaussianMGF (information time) (information.le time)
      (fun observation => (ideal (time + 1) observation).value - mean.value) (proxy (time + 1))
      UniformUnit.law := by
  simpa only [ideal, sub_self] using
    Sequential.zero_conditional UniformUnit.law information time (proxy (time + 1))

theorem exact_numerical_error (time : ℕ) (observation : I) :
    |(numerical time observation).value - (ideal time observation).value| = (claim.numericalError : ℝ) := by
  have difference : (numerical time observation).value - (ideal time observation).value = (1 / 1000 : ℝ) := by
    unfold numerical
    ring
  rw [difference]
  norm_num [claim]

#print axioms exact_proxies
#print axioms initial_observation_is_distinct
#print axioms adapted
#print axioms initial_moment
#print axioms later_moment
#print axioms exact_numerical_error

end GeoLean.Statistics.ContinuousPredictableSequence

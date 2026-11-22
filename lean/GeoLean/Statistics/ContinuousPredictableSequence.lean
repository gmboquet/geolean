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

noncomputable def stopping (observation : I) : ℕ :=
  if (observation : ℝ) ≤ 1 / 2 then 0 else 2

theorem stopping_measurable : Measurable stopping := by
  unfold stopping
  exact measurable_const.piecewise (measurableSet_le measurable_subtype_coe measurable_const) measurable_const

theorem stopping_lawful : IsStoppingTime information stopping := by
  intro time
  change MeasurableSet {observation : I | stopping observation ≤ time}
  exact measurableSet_le stopping_measurable measurable_const

theorem stopping_masses :
    UniformUnit.law.real {observation | stopping observation = 0} = (1 / 2 : ℝ) ∧
      UniformUnit.law.real {observation | stopping observation = 2} = (1 / 2 : ℝ) := by
  let early : Set I := {observation | (observation : ℝ) ≤ 1 / 2}
  have earlyExact : {observation | stopping observation = 0} = early := by
    ext observation
    simp only [Set.mem_setOf_eq, stopping, early]
    split_ifs <;> simp_all
  have lateExact : {observation | stopping observation = 2} = earlyᶜ := by
    ext observation
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, stopping, early]
    split_ifs <;> simp_all
  have earlyMass : UniformUnit.law.real early = 1 / 2 := UniformUnit.threshold_mass _ (by norm_num) (by norm_num)
  have earlyMeasurable : MeasurableSet early := measurableSet_le measurable_subtype_coe measurable_const
  have combined := measureReal_add_measureReal_compl (μ := UniformUnit.law) earlyMeasurable
  rw [measureReal_univ_eq_one, earlyMass] at combined
  rw [earlyExact, lateExact]
  exact ⟨earlyMass, by linarith⟩

theorem exact_prefix_proxies :
    claim.cumulative 0 = 1 / 4 ∧ claim.cumulative 1 = 3 / 8 ∧ claim.cumulative 2 = 7 / 16 := by
  decide +kernel

theorem exact_prefix_radii :
    claim.radius 0 = 3751 / 1000 ∧ claim.radius 1 = 4377 / 2000 ∧ claim.radius 2 = 9881 / 6000 := by
  have quotient0 : (claim.reciprocalRisk 0).num.natAbs = 80 := by decide +kernel
  have quotient1 : (claim.reciprocalRisk 1).num.natAbs = 240 := by decide +kernel
  have quotient2 : (claim.reciprocalRisk 2).num.natAbs = 480 := by decide +kernel
  have log80 : Nat.log 2 80 = 6 := Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)
  have log240 : Nat.log 2 240 = 7 := Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)
  have log480 : Nat.log 2 480 = 8 := Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)
  have log0 : claim.logBound 0 = 7 := by simp [SequentialPredictable.Claim.logBound, quotient0, log80]
  have log1 : claim.logBound 1 = 8 := by simp [SequentialPredictable.Claim.logBound, quotient1, log240]
  have log2 : claim.logBound 2 = 9 := by simp [SequentialPredictable.Claim.logBound, quotient2, log480]
  obtain ⟨prefix0, prefix1, prefix2⟩ := exact_prefix_proxies
  simp only [SequentialPredictable.Claim.radius, prefix0, prefix1, prefix2, log0, log1, log2]
  norm_num [claim]

#print axioms exact_proxies
#print axioms initial_observation_is_distinct
#print axioms adapted
#print axioms initial_moment
#print axioms later_moment
#print axioms exact_numerical_error
#print axioms stopping_measurable
#print axioms stopping_lawful
#print axioms stopping_masses
#print axioms exact_prefix_proxies
#print axioms exact_prefix_radii

end GeoLean.Statistics.ContinuousPredictableSequence

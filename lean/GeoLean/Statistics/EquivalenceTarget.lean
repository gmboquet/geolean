import GeoLean.Statistics.InferenceTarget
import GeoLean.Statistics.Risk

/-! Decisions for prospectively selected point-null and equivalence hypotheses. -/
namespace GeoLean.Statistics.EquivalenceTarget

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.InferenceTarget (Request Hypothesis)
open GeoLean.Statistics.JointProxyInference (Band)
open MeasureTheory

inductive Verdict where
  | nullRejected
  | nullUnresolved
  | equivalent
  | outsideEquivalence
  | equivalenceUnresolved
  deriving DecidableEq, Repr

def decideInterval (band : Band) : Hypothesis → Verdict
  | .pointNull null =>
      if null < band.lower ∨ band.upper < null then .nullRejected else .nullUnresolved
  | .equivalence left right =>
      if left < band.lower ∧ band.upper < right then .equivalent
      else if band.upper ≤ left ∨ right ≤ band.lower then .outsideEquivalence
      else .equivalenceUnresolved

def Asserts (effect : ℝ) : Hypothesis → Verdict → Prop
  | .pointNull null, .nullRejected => effect ≠ (null : ℝ)
  | .pointNull _, .nullUnresolved => True
  | .equivalence left right, .equivalent => (left : ℝ) < effect ∧ effect < (right : ℝ)
  | .equivalence left right, .outsideEquivalence => effect ≤ (left : ℝ) ∨ (right : ℝ) ≤ effect
  | .equivalence .., .equivalenceUnresolved => True
  | _, _ => False

theorem decideInterval_sound (band : Band) (effect : ℝ) (claim : Hypothesis)
    (contained : band.Contains effect) : Asserts effect claim (decideInterval band claim) := by
  cases claim with
  | pointNull null =>
    simp only [decideInterval]
    split
    next exclusion =>
      change effect ≠ (null : ℝ)
      intro equal
      rw [equal] at contained
      rcases exclusion with below | above
      · exact (not_lt_of_ge contained.1) (by exact_mod_cast below)
      · exact (not_lt_of_ge contained.2) (by exact_mod_cast above)
    next => trivial
  | equivalence left right =>
    simp only [decideInterval]
    split
    next inside =>
      change (left : ℝ) < effect ∧ effect < (right : ℝ)
      exact ⟨lt_of_lt_of_le (by exact_mod_cast inside.1) contained.1,
        lt_of_le_of_lt contained.2 (by exact_mod_cast inside.2)⟩
    next =>
      split
      next outside =>
        change effect ≤ (left : ℝ) ∨ (right : ℝ) ≤ effect
        rcases outside with below | above
        · exact Or.inl (contained.2.trans (by exact_mod_cast below))
        · exact Or.inr ((by exact_mod_cast above : (right : ℝ) ≤ (band.lower : ℝ)).trans contained.1)
      next => trivial

theorem pointNull_unresolved_of_containment (band : Band) (null : ℚ)
    (inside : band.lower ≤ null ∧ null ≤ band.upper) :
    decideInterval band (.pointNull null) = .nullUnresolved := by
  unfold decideInterval
  simp [not_lt_of_ge inside.1, not_lt_of_ge inside.2]

theorem equivalent_requires_both_registered_margins (band : Band) (left right : ℚ)
    (decided : decideInterval band (.equivalence left right) = .equivalent) :
    left < band.lower ∧ band.upper < right := by
  simp only [decideInterval] at decided
  split at decided
  next enclosed => exact enclosed
  next => split at decided <;> cases decided

/-- An interval's coverage theorem belongs to the same registered law,
population and comparison throughout this decision. -/
structure Experiment (Ω : Type*) [MeasurableSpace Ω] (selected : Request) where
  lawOriginal : SourceIndex
  population : SourceIndex
  registration : SourceIndex
  coverageWarrant : SourceIndex
  comparison : Hypothesis
  exact_target : selected.target = .hypothesis lawOriginal population registration comparison
  registered : comparison.Valid
  law : Measure Ω
  probability : IsProbabilityMeasure law
  effect : ℝ
  interval : Ω → Band
  intervals_ordered : ∀ world, (interval world).Ordered
  risk : ℚ
  risk_valid : 0 ≤ risk ∧ risk ≤ 1
  coverage : Risk.Bound law {world | ¬ (interval world).Contains effect} (risk : ℝ)

def Experiment.verdict {Ω : Type*} [MeasurableSpace Ω] {selected : Request}
    (experiment : Experiment Ω selected) (world : Ω) : Verdict :=
  decideInterval (experiment.interval world) experiment.comparison

theorem Experiment.conditional_assertion_failure {Ω : Type*} [MeasurableSpace Ω] {selected : Request}
    (experiment : Experiment Ω selected) :
    Risk.Bound experiment.law
      {world | ¬ Asserts experiment.effect experiment.comparison (experiment.verdict world)}
      (experiment.risk : ℝ) := by
  letI := experiment.probability
  have within : {world | ¬ Asserts experiment.effect experiment.comparison (experiment.verdict world)} ⊆
      {world | ¬ (experiment.interval world).Contains experiment.effect} := by
    intro world wrong enclosed
    exact wrong (decideInterval_sound _ _ _ enclosed)
  exact ⟨(measureReal_mono within).trans experiment.coverage.bound⟩

#print axioms decideInterval_sound
#print axioms pointNull_unresolved_of_containment
#print axioms equivalent_requires_both_registered_margins
#print axioms Experiment.conditional_assertion_failure

end GeoLean.Statistics.EquivalenceTarget

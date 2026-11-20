import GeoLean.PhysicalDecision

open MeasureTheory

namespace GeoLeanExamples.Bernoulli

def zero : GeoLean.Bernoulli.Parameter := ⟨0,by constructor <;> norm_num⟩
def one : GeoLean.Bernoulli.Parameter := ⟨1,by constructor <;> norm_num⟩

example : GeoLean.Bernoulli.marginal zero {true} = 0 := by
  simpa [zero] using GeoLean.Bernoulli.marginal_true zero

example : GeoLean.Bernoulli.marginal one {true} = 1 := by
  simpa [one] using GeoLean.Bernoulli.marginal_true one

example : ∫ ω, GeoLean.Bernoulli.sample 7 (3/2) 0 ω ∂GeoLean.Bernoulli.law 7 zero = 0 := by
  simpa [zero] using GeoLean.Bernoulli.sample_expectation 7 zero (3/2) 0

example : ∫ ω, GeoLean.Bernoulli.sample 7 (3/2) 6 ω ∂GeoLean.Bernoulli.law 7 one = 3/2 := by
  simpa [one] using GeoLean.Bernoulli.sample_expectation 7 one (3/2) 6

/-- Failure of every solve is still a total conforming trace. -/
def allFallback (n : ℕ) (q numerical : ℝ) : GeoLean.Procedure.Trace n q numerical where
  candidate := fun _ _ ↦ 0
  error := fun _ _ ↦ 0
  fallback := fun _ _ ↦ true
  valid := by intro i ω impossible; cases impossible

/-- Input-correlated failures are permitted, rather than an unreported solver-
    independence assumption. Here every true input fails and uses full support. -/
def correlatedFailures (n : ℕ) (q : ℝ) : GeoLean.Procedure.Trace n q 0 where
  candidate := fun _ _ ↦ 0
  error := fun _ _ ↦ 0
  fallback := fun i ω ↦ ω i
  valid := by
    intro i ω falseInput
    simp [GeoLean.Bernoulli.sample,GeoLean.Bernoulli.output,falseInput]

example : ∀ i ω, GeoLean.Procedure.lower (correlatedFailures 10 (1/2)) 0 i ω ≤
    GeoLean.Bernoulli.sample 10 (1/2) i ω ∧
    GeoLean.Bernoulli.sample 10 (1/2) i ω ≤
      GeoLean.Procedure.upper (correlatedFailures 10 (1/2)) 1 i ω := by
  apply GeoLean.Procedure.trace_enclosure <;> norm_num

end GeoLeanExamples.Bernoulli

import GeoLeanExamples.Bernoulli
open MeasureTheory

-- The mean is theta*q. At theta=0 it cannot be q=1.
example : ∫ ω, GeoLean.Bernoulli.sample 1 1 0 ω ∂GeoLean.Bernoulli.law 1 GeoLeanExamples.Bernoulli.zero = 1 := by
  simpa [GeoLeanExamples.Bernoulli.zero] using
    GeoLean.Bernoulli.sample_expectation 1 GeoLeanExamples.Bernoulli.zero 1 0

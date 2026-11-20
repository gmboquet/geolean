import GeoLeanExamples.Statistical
open GeoLean GeoLeanExamples.Statistical

-- A false exact probability bound must fail to produce a proof.
example : Valid fourFlips modelAssumptions assertedClaim 0 := by
  intro world _
  cases world <;> decide

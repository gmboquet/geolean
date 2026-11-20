import GeoLeanExamples.Bernoulli

-- A true input has exact output 1/2. It cannot be finalized as a successful
-- zero-error zero output; a failure must retain its support fallback.
def falseTrace : GeoLean.Procedure.Trace 1 (1/2) 0 where
  candidate := fun _ _ ↦ 0
  error := fun _ _ ↦ 0
  fallback := fun _ _ ↦ false
  valid := by
    intro i ω _
    simp [GeoLean.Bernoulli.sample,GeoLean.Bernoulli.output]

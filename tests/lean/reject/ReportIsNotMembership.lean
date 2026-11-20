import GeoLeanExamples.RecordedRun

-- An endpoint equality cannot establish that a fixed target belongs to this
-- realized interval. Its upper endpoint is 1/10, below the proposed mean 1/2.
example : (1/2:ℝ) ≤ GeoLean.Procedure.intervalUpper GeoLeanExamples.RecordedRun.trace 1 (1/10)
    GeoLeanExamples.RecordedRun.data := by
  exact GeoLeanExamples.RecordedRun.endpoints.2

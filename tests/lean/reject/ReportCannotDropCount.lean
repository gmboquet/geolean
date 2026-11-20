import GeoLeanExamples.RecordedRun
open scoped BigOperators

-- One retained entry cannot instantiate a two-draw procedure.
example : (∑ i : Fin 1, (GeoLeanExamples.RecordedRun.blocks i).count) = 2 := by decide +kernel

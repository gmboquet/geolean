import GeoLean.Statistics.MeanReport
import GeoLean.Statistics.UniformBoxSource

namespace GeoLean.Statistics.MeanReportSource
open GeoLean.Wire GeoLean.Wire.Fields

def claim? (bits : Nat) (value : Value) : Option MeanReport.Claim := do
  let f ← object? ["format","procedure","inputs","values","execution_error","center","radius"] value
  literal? "scicert-mean-report-claim/0.1" (← field? f "format")
  let procedure ← UniformBoxSource.claim? bits (← field? f "procedure")
  let inputs ← array? (array? (rational? bits)) (← field? f "inputs")
  let values ← array? (rational? bits) (← field? f "values")
  if inputs.length ≤ 128 ∧ values.length ≤ 128 ∧ (inputs.all (fun row => row.length ≤ 16)) then
    some ⟨procedure,inputs,values,← rational? bits (← field? f "execution_error"),
      ← rational? bits (← field? f "center"),← rational? bits (← field? f "radius")⟩
  else none
end GeoLean.Statistics.MeanReportSource

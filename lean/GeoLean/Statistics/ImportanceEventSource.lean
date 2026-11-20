import GeoLean.Statistics.ImportanceEvent
import GeoLean.General.AffineFamilySource

namespace GeoLean.Statistics.ImportanceEventSource
open GeoLean.Wire GeoLean.Wire.Fields

def claim? (bits : Nat) (value : Value) : Option ImportanceEvent.Claim := do
  let f ← object? ["format","family","statistics","coordinate","split","proposal_mass", "threshold","inputs","lower","upper"] value
  literal? "scicert-importance-event-claim/0.1" (← field? f "format")
  some ⟨← GeoLean.General.AffineFamilySource.claim? bits (← field? f "family"),
    ← BoundedIIDSource.decodeClaim (← field? f "statistics"),
    ← natural? 15 (← field? f "coordinate"),← rational? 256 (← field? f "split"),
    ← rational? 256 (← field? f "proposal_mass"),← rational? 256 (← field? f "threshold"),
    ← array? (array? (rational? 256)) (← field? f "inputs"),
    ← rational? 256 (← field? f "lower"),← rational? 256 (← field? f "upper")⟩
end GeoLean.Statistics.ImportanceEventSource

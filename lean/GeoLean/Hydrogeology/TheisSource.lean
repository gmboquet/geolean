import GeoLean.Hydrogeology.Theis
import GeoLean.Wire.Fields

namespace GeoLean.Hydrogeology.TheisSource
open GeoLean.Wire GeoLean.Wire.Fields GeoLean.Hydrogeology.Theis

def readModel (value : Value) : Option Model := do
  let fields ← object? ["format", "discharge_m3_s", "transmissivity_m2_s", "storativity", "radius_m",
    "elapsed_s", "initial_head_m"] value
  literal? "scicert-theis/1" (← field? fields "format")
  let get name := field? fields name >>= rational? 64
  some ⟨← get "discharge_m3_s", ← get "transmissivity_m2_s", ← get "storativity",
    ← get "radius_m", ← get "elapsed_s", ← get "initial_head_m"⟩

private def readBand (value : Value) : Option (ℚ × ℚ) := do
  let fields ← object? ["lower", "upper"] value
  some (← rational? 512 (← field? fields "lower"), ← rational? 512 (← field? fields "upper"))

def readEnclosure (digest : String) (value : Value) : Option Enclosure := do
  let fields ← object? ["format", "input_sha256", "u", "log_argument", "log_power_of_two", "well_function",
    "drawdown_m", "head_m"] value
  literal? "scicert-theis-result/1" (← field? fields "format")
  literal? digest (← field? fields "input_sha256")
  let u ← rational? 512 (← field? fields "u")
  let x ← rational? 512 (← field? fields "log_argument")
  let k ← natural? 44 (← field? fields "log_power_of_two")
  let w ← readBand (← field? fields "well_function")
  let s ← readBand (← field? fields "drawdown_m")
  let h ← readBand (← field? fields "head_m")
  some ⟨u, x, k, w.1, w.2, s.1, s.2, h.1, h.2⟩

/-- Reopen both originals. The caller supplies the independently computed raw request digest. -/
def checkOriginal (modelBytes reportBytes : List UInt8) (limits : Limits) (digest : String) : Option Unit := do
  let model ← decodeBytes readModel modelBytes limits
  let report ← decodeBytes (readEnclosure digest) reportBytes limits
  guard (Admissible model report)

theorem checkOriginal_sound {modelBytes reportBytes limits digest}
    (checked : checkOriginal modelBytes reportBytes limits digest = some ()) :
    ∃ m r, decodeBytes readModel modelBytes limits = some m ∧
      decodeBytes (readEnclosure digest) reportBytes limits = some r ∧ Encloses m r := by
  simp [checkOriginal, Option.bind_eq_some_iff] at checked
  obtain ⟨m, hm, r, hr, accepted⟩ := checked
  exact ⟨m, r, hm, hr, enclosure_sound accepted⟩

#print axioms checkOriginal_sound
end GeoLean.Hydrogeology.TheisSource

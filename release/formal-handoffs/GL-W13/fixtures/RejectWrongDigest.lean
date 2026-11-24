import GeoLean.W13.RiskSelectionFixture

namespace GeoLean.W13.RiskSelectionFixture

def staleTieSelection : List UInt8 := (include_str "selection-wrong-digest.json").toUTF8.data.toList

open GeoLean.Wire GeoLean.Wire.Fields GeoLean.Scientific.Roots

theorem wrong_digest_is_refused {atoms claimed : List RiskAtomData}
    (source : decodeBytes (array? decodeRiskAtom) originalRoster limits = some atoms)
    (target : decodeBytes (array? decodeRiskAtom) staleTieSelection limits = some claimed)
    (mismatch : select atoms ≠ claimed.map projectAtom) :
    observe originalRoster staleTieSelection = .selectionMismatch := by
  simp [observe, source, target, mismatch]

#guard observe originalRoster staleTieSelection = .selectionMismatch
#eval observe originalRoster staleTieSelection
#print axioms wrong_digest_is_refused

end GeoLean.W13.RiskSelectionFixture

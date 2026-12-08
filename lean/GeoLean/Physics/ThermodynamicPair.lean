import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Closed-pair first- and second-law bookkeeping.

The exchanged energy and entropy enter the two subsystems with opposite
signs. External work and nonnegative entropy production are explicit terms.
The theorem does not determine a constitutive heat flux, temperature,
equation of state, or the validity of an application-specific closure.
-/

namespace GeoLean.Physics.ThermodynamicPair

structure Pair where
  energy₁ : ℚ
  energy₂ : ℚ
  entropy₁ : ℚ
  entropy₂ : ℚ
  deriving DecidableEq, Repr

/-- Integrated first-law energy exchange and second-law entropy ledger. -/
def advance (state : Pair) (internalEnergyTransfer externalWork₁ externalWork₂
    internalEntropyTransfer production₁ production₂ : ℚ) : Pair :=
  { energy₁ := state.energy₁ + internalEnergyTransfer + externalWork₁
    energy₂ := state.energy₂ - internalEnergyTransfer + externalWork₂
    entropy₁ := state.entropy₁ + internalEntropyTransfer + production₁
    entropy₂ := state.entropy₂ - internalEntropyTransfer + production₂ }

def totalEnergy (state : Pair) : ℚ := state.energy₁ + state.energy₂
def totalEntropy (state : Pair) : ℚ := state.entropy₁ + state.entropy₂

/-- Internal transfer cancels; only external work changes total energy. -/
theorem first_law_total (state : Pair) (exchange work₁ work₂ entropyExchange
    production₁ production₂ : ℚ) :
    totalEnergy (advance state exchange work₁ work₂ entropyExchange
      production₁ production₂) = totalEnergy state + work₁ + work₂ := by
  unfold totalEnergy advance
  ring

/-- Internal transfer cancels; entropy production is the total change. -/
theorem second_law_total (state : Pair) (exchange work₁ work₂ entropyExchange
    production₁ production₂ : ℚ) :
    totalEntropy (advance state exchange work₁ work₂ entropyExchange
      production₁ production₂) = totalEntropy state + production₁ + production₂ := by
  unfold totalEntropy advance
  ring

theorem isolated_entropy_nondecreasing (state : Pair)
    (exchange entropyExchange production₁ production₂ : ℚ)
    (firstProduction : 0 ≤ production₁) (secondProduction : 0 ≤ production₂) :
    totalEntropy state ≤ totalEntropy
      (advance state exchange 0 0 entropyExchange production₁ production₂) := by
  rw [second_law_total]
  linarith

#print axioms first_law_total
#print axioms second_law_total
#print axioms isolated_entropy_nondecreasing

end GeoLean.Physics.ThermodynamicPair

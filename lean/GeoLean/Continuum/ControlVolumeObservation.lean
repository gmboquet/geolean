import Mathlib.Tactic

/-! Bounds for mean flow through the unresolved face of a conservative control volume.
The balance and each operand enclosure are hypotheses supplied by the scientific
application. -/

namespace GeoLean.Continuum.ControlVolumeObservation

open scoped BigOperators

def inwardVolume (positiveInward : Bool) (volume : ℝ) : ℝ :=
  if positiveInward then volume else -volume

def inwardLower (positiveInward : Bool) (lower upper : ℝ) : ℝ :=
  if positiveInward then lower else -upper

def inwardUpper (positiveInward : Bool) (lower upper : ℝ) : ℝ :=
  if positiveInward then upper else -lower

theorem oriented_mem (positiveInward : Bool) {volume lower upper : ℝ}
    (lo : lower ≤ volume) (hi : volume ≤ upper) :
    inwardLower positiveInward lower upper ≤ inwardVolume positiveInward volume ∧
    inwardVolume positiveInward volume ≤ inwardUpper positiveInward lower upper := by
  cases positiveInward
  · simpa [inwardLower, inwardVolume, inwardUpper] using
      And.intro (neg_le_neg hi) (neg_le_neg lo)
  · simpa [inwardLower, inwardVolume, inwardUpper] using And.intro lo hi

theorem storage_change_mem {opening closing openingLower openingUpper closingLower closingUpper : ℝ}
    (openLo : openingLower ≤ opening) (openHi : opening ≤ openingUpper)
    (closeLo : closingLower ≤ closing) (closeHi : closing ≤ closingUpper) :
    closingLower - openingUpper ≤ closing - opening ∧
    closing - opening ≤ closingUpper - openingLower :=
  ⟨sub_le_sub closeLo openHi, sub_le_sub closeHi openLo⟩

theorem outward_mean_mem {Term : Type*} [Fintype Term]
    (positiveInward : Term → Bool) (volume lower upper : Term → ℝ)
    (span change changeLower changeUpper meanOut : ℝ)
    (spanPositive : 0 < span)
    (termLow : ∀ i, lower i ≤ volume i)
    (termHigh : ∀ i, volume i ≤ upper i)
    (changeLow : changeLower ≤ change)
    (changeHigh : change ≤ changeUpper)
    (balance : change = (∑ i, inwardVolume (positiveInward i) (volume i)) - meanOut * span) :
    ((∑ i, inwardLower (positiveInward i) (lower i) (upper i)) - changeUpper) / span ≤ meanOut ∧
    meanOut ≤ ((∑ i, inwardUpper (positiveInward i) (lower i) (upper i)) - changeLower) / span := by
  have inwardLo : (∑ i, inwardLower (positiveInward i) (lower i) (upper i)) ≤
      ∑ i, inwardVolume (positiveInward i) (volume i) :=
    Finset.sum_le_sum fun i _ => (oriented_mem (positiveInward i) (termLow i) (termHigh i)).1
  have inwardHi : (∑ i, inwardVolume (positiveInward i) (volume i)) ≤
      ∑ i, inwardUpper (positiveInward i) (lower i) (upper i) :=
    Finset.sum_le_sum fun i _ => (oriented_mem (positiveInward i) (termLow i) (termHigh i)).2
  constructor
  · apply (div_le_iff₀ spanPositive).mpr
    linarith only [inwardLo, changeHigh, balance]
  · apply (le_div_iff₀ spanPositive).mpr
    linarith only [inwardHi, changeLow, balance]

#print axioms storage_change_mem
#print axioms outward_mean_mem

end GeoLean.Continuum.ControlVolumeObservation

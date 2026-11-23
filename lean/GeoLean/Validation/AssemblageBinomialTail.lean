import GeoLean.Validation.AssemblageCalibrationCounts
import Mathlib.Data.Nat.Choose.Sum

/-! Exact binomial upper-tail arithmetic for the registered calibration counts.
Success and failure weights have the same positive total at every trial. -/
namespace GeoLean.Validation.AssemblageObservation

private def binomialMass (trials successes successWeight failureWeight : ℕ) : ℕ :=
  successWeight ^ successes * failureWeight ^ (trials - successes) * trials.choose successes

def upperTailNumerator (trials cutoff successWeight failureWeight : ℕ) : ℕ :=
  ∑ successes ∈ (Finset.range (trials + 1)).filter (cutoff ≤ ·),
    binomialMass trials successes successWeight failureWeight

theorem upperTailNumerator_zeroCutoff (trials successWeight failureWeight : ℕ) :
    upperTailNumerator trials 0 successWeight failureWeight =
      (successWeight + failureWeight) ^ trials := by
  simpa [upperTailNumerator, binomialMass] using (add_pow successWeight failureWeight trials).symm

theorem upperTailNumerator_le_total (trials cutoff successWeight failureWeight : ℕ) :
    upperTailNumerator trials cutoff successWeight failureWeight ≤
      (successWeight + failureWeight) ^ trials := by
  rw [← upperTailNumerator_zeroCutoff]
  apply Finset.sum_le_sum_of_subset
  intro successes included
  simp only [Finset.mem_filter, Nat.zero_le, and_true] at included ⊢
  exact included.1

def upperTail (trials cutoff successWeight failureWeight : ℕ) : ℚ :=
  Rat.divInt (upperTailNumerator trials cutoff successWeight failureWeight)
    ((successWeight + failureWeight) ^ trials : ℕ)

def upperTailAtMost (trials cutoff successWeight failureWeight : ℕ) (risk : ℚ) : Bool :=
  decide ((upperTailNumerator trials cutoff successWeight failureWeight : ℤ) * risk.den ≤
    risk.num * ((successWeight + failureWeight) ^ trials : ℕ))

theorem upperTailAtMost_exact (trials cutoff successWeight failureWeight : ℕ) (risk : ℚ)
    (positiveTotal : 0 < successWeight + failureWeight) :
    upperTailAtMost trials cutoff successWeight failureWeight risk = true ↔
      upperTail trials cutoff successWeight failureWeight ≤ risk := by
  have denominatorPositive : 0 < (((successWeight + failureWeight) ^ trials : ℕ) : ℤ) := by
    exact_mod_cast pow_pos positiveTotal trials
  have riskDenominatorPositive : 0 < (risk.den : ℤ) := by exact_mod_cast risk.den_pos
  conv_rhs => rw [← Rat.num_divInt_den risk]
  simp only [upperTailAtMost, upperTail, decide_eq_true_eq,
    Rat.divInt_le_divInt denominatorPositive riskDenominatorPositive]

#print axioms upperTailNumerator_zeroCutoff
#print axioms upperTailNumerator_le_total
#print axioms upperTailAtMost_exact

end GeoLean.Validation.AssemblageObservation

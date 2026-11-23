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

private theorem binomialMass_succ_succ (trials successes successWeight failureWeight : ℕ)
    (within : successes ≤ trials) :
    binomialMass trials.succ successes.succ successWeight failureWeight =
      successWeight * binomialMass trials successes successWeight failureWeight +
      failureWeight * binomialMass trials successes.succ successWeight failureWeight := by
  unfold binomialMass
  rw [Nat.choose_succ_succ, Nat.succ_sub_succ_eq_sub, mul_add]
  rcases Nat.lt_or_eq_of_le within with interior | last
  · have exponent : trials - successes = (trials - successes.succ) + 1 := by omega
    rw [exponent, pow_succ, pow_succ]
    ring
  · subst successes
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self trials)]
    simp only [Nat.sub_self, pow_zero, mul_one, mul_zero, add_zero, pow_succ]
    ring

theorem upperTailNumerator_succ (trials cutoff successWeight failureWeight : ℕ) :
    upperTailNumerator trials.succ cutoff.succ successWeight failureWeight =
      successWeight * upperTailNumerator trials cutoff successWeight failureWeight +
      failureWeight * upperTailNumerator trials cutoff.succ successWeight failureWeight := by
  let mass (successes : ℕ) := binomialMass trials successes successWeight failureWeight
  have shift :
      (∑ i ∈ Finset.range (trials + 1), if cutoff ≤ i then mass i.succ else 0) =
        ∑ i ∈ Finset.range (trials + 1), if cutoff.succ ≤ i then mass i else 0 := by
    rw [Finset.sum_range_succ (fun i => if cutoff ≤ i then mass i.succ else 0) trials,
      Finset.sum_range_succ' (fun i => if cutoff.succ ≤ i then mass i else 0) trials]
    have pastLast : mass trials.succ = 0 := by
      simp [mass, binomialMass]
    simp [pastLast]
  simp only [upperTailNumerator, Finset.sum_filter]
  rw [Finset.sum_range_succ' _ (trials + 1)]
  simp only [if_neg (Nat.not_succ_le_zero cutoff), add_zero, Nat.succ_le_succ_iff]
  calc
    _ = ∑ i ∈ Finset.range (trials + 1), (
        successWeight * (if cutoff ≤ i then mass i else 0) +
        failureWeight * (if cutoff ≤ i then mass i.succ else 0)) := by
      apply Finset.sum_congr rfl
      intro i included
      by_cases atCutoff : cutoff ≤ i
      · simp only [if_pos atCutoff]
        exact binomialMass_succ_succ trials i successWeight failureWeight
          (Nat.le_of_lt_succ (Finset.mem_range.mp included))
      · simp [atCutoff]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, shift]

theorem upperTail_succ (trials cutoff successWeight failureWeight : ℕ)
    (positiveTotal : 0 < successWeight + failureWeight) :
    upperTail trials.succ cutoff.succ successWeight failureWeight =
      ((successWeight : ℚ) / (successWeight + failureWeight : ℕ)) *
        upperTail trials cutoff successWeight failureWeight +
      ((failureWeight : ℚ) / (successWeight + failureWeight : ℕ)) *
        upperTail trials cutoff.succ successWeight failureWeight := by
  have positiveRational : 0 < (successWeight : ℚ) + failureWeight := by exact_mod_cast positiveTotal
  simp only [upperTail, upperTailNumerator_succ, Rat.divInt_eq_div]
  push_cast
  rw [pow_succ]
  field_simp [ne_of_gt positiveRational]

#print axioms upperTailNumerator_zeroCutoff
#print axioms upperTailNumerator_le_total
#print axioms upperTailAtMost_exact
#print axioms upperTailNumerator_succ
#print axioms upperTail_succ

end GeoLean.Validation.AssemblageObservation

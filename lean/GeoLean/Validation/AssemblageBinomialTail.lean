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

theorem upperTail_antitone_cutoff (trials successWeight failureWeight : ℕ) :
    Antitone (fun cutoff => upperTail trials cutoff successWeight failureWeight) := by
  intro low high ordered
  have numeratorOrdered :
      upperTailNumerator trials high successWeight failureWeight ≤
        upperTailNumerator trials low successWeight failureWeight := by
    apply Finset.sum_le_sum_of_subset
    intro successes included
    simp only [Finset.mem_filter] at included ⊢
    exact ⟨included.1, ordered.trans included.2⟩
  simp only [upperTail, Rat.divInt_eq_div, Int.cast_natCast]
  exact div_le_div_of_nonneg_right (by exact_mod_cast numeratorOrdered) (by positivity)

theorem upperTail_zeroCutoff (trials successWeight failureWeight : ℕ)
    (positiveTotal : 0 < successWeight + failureWeight) :
    upperTail trials 0 successWeight failureWeight = 1 := by
  simp only [upperTail, upperTailNumerator_zeroCutoff, Rat.divInt_eq_div]
  apply div_self
  exact_mod_cast pow_ne_zero trials positiveTotal.ne'

theorem upperTail_monotone_success (trials cutoff total : ℕ) (positiveTotal : 0 < total)
    {low high : ℕ} (ordered : low ≤ high) (withinTotal : high ≤ total) :
    upperTail trials cutoff low (total - low) ≤ upperTail trials cutoff high (total - high) := by
  have lowTotal : low + (total - low) = total := Nat.add_sub_of_le (ordered.trans withinTotal)
  have highTotal : high + (total - high) = total := Nat.add_sub_of_le withinTotal
  have lowPositive : 0 < low + (total - low) := by rwa [lowTotal]
  have highPositive : 0 < high + (total - high) := by rwa [highTotal]
  let lowSuccess : ℚ := (low : ℚ) / total
  let highSuccess : ℚ := (high : ℚ) / total
  have complementary {weight : ℕ} (within : weight ≤ total) :
      ((total - weight : ℕ) : ℚ) / total = 1 - (weight : ℚ) / total := by
    apply eq_sub_of_add_eq
    rw [← add_div, ← Nat.cast_add, Nat.sub_add_cancel within]
    exact div_self (by exact_mod_cast positiveTotal.ne')
  have lowFailure : ((total - low : ℕ) : ℚ) / total = 1 - lowSuccess :=
    complementary (ordered.trans withinTotal)
  have highFailure : ((total - high : ℕ) : ℚ) / total = 1 - highSuccess :=
    complementary withinTotal
  have successOrdered : lowSuccess ≤ highSuccess := by
    exact div_le_div_of_nonneg_right (by exact_mod_cast ordered) (by positivity)
  have lowSuccessNonnegative : 0 ≤ lowSuccess := by dsimp [lowSuccess]; positivity
  have lowFailureNonnegative : 0 ≤ 1 - lowSuccess := by rw [← lowFailure]; positivity
  induction trials generalizing cutoff with
  | zero =>
    cases cutoff with
    | zero => rw [upperTail_zeroCutoff _ _ _ lowPositive, upperTail_zeroCutoff _ _ _ highPositive]
    | succ cutoff => simp [upperTail, upperTailNumerator, Rat.divInt_eq_div]
  | succ trials ih =>
    cases cutoff with
    | zero => rw [upperTail_zeroCutoff _ _ _ lowPositive, upperTail_zeroCutoff _ _ _ highPositive]
    | succ cutoff =>
      rw [upperTail_succ _ _ _ _ lowPositive, upperTail_succ _ _ _ _ highPositive]
      simp only [lowTotal, highTotal, lowFailure, highFailure]
      let highBefore := upperTail trials cutoff high (total - high)
      let highAfter := upperTail trials cutoff.succ high (total - high)
      change lowSuccess * upperTail trials cutoff low (total - low) +
        (1 - lowSuccess) * upperTail trials cutoff.succ low (total - low) ≤
        highSuccess * highBefore + (1 - highSuccess) * highAfter
      calc
        _ ≤ lowSuccess * highBefore + (1 - lowSuccess) * highAfter :=
          add_le_add (mul_le_mul_of_nonneg_left (ih cutoff) lowSuccessNonnegative)
            (mul_le_mul_of_nonneg_left (ih cutoff.succ) lowFailureNonnegative)
        _ ≤ _ := by
          have adjacent : highAfter ≤ highBefore :=
            upperTail_antitone_cutoff trials high (total - high) (Nat.le_succ cutoff)
          nlinarith [mul_nonneg (sub_nonneg.mpr successOrdered) (sub_nonneg.mpr adjacent)]

private theorem upperTailNumerator_scale (trials cutoff success failure factor : ℕ) :
    upperTailNumerator trials cutoff (success * factor) (failure * factor) =
      factor ^ trials * upperTailNumerator trials cutoff success failure := by
  unfold upperTailNumerator
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro successes member
  have within : successes ≤ trials := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp member).1)
  calc
    _ = (factor ^ successes * factor ^ (trials - successes)) *
        binomialMass trials successes success failure := by
      simp only [binomialMass, mul_pow]
      ac_rfl
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le within]

theorem upperTail_scale (trials cutoff success failure : ℕ) {factor : ℕ}
    (factorPositive : 0 < factor) :
    upperTail trials cutoff (success * factor) (failure * factor) =
      upperTail trials cutoff success failure := by
  simp only [upperTail, upperTailNumerator_scale, ← Nat.add_mul, mul_pow, Rat.divInt_eq_div,
    Int.cast_mul, Int.cast_pow, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow]
  have factorNonzero : (factor : ℚ) ^ trials ≠ 0 := by positivity
  rw [mul_comm ((factor : ℚ) ^ trials)]
  exact mul_div_mul_right _ _ factorNonzero

/-- Monotonicity for rational success probabilities that may have different
    denominators. Each pair of weights represents one positive-total law. -/
theorem upperTail_monotone_probability (trials cutoff : ℕ) {lowSuccess lowFailure highSuccess highFailure : ℕ}
    (lowPositive : 0 < lowSuccess + lowFailure) (highPositive : 0 < highSuccess + highFailure)
    (ordered : (lowSuccess : ℚ) / (lowSuccess + lowFailure : ℕ) ≤
      (highSuccess : ℚ) / (highSuccess + highFailure : ℕ)) :
    upperTail trials cutoff lowSuccess lowFailure ≤ upperTail trials cutoff highSuccess highFailure := by
  let lowTotal := lowSuccess + lowFailure
  let highTotal := highSuccess + highFailure
  let common := lowTotal * highTotal
  have cross : lowSuccess * highTotal ≤ highSuccess * lowTotal := by
    have lowQ : (0 : ℚ) < (lowTotal : ℚ) := by exact_mod_cast lowPositive
    have highQ : (0 : ℚ) < (highTotal : ℚ) := by exact_mod_cast highPositive
    exact_mod_cast (div_le_div_iff₀ lowQ highQ).mp ordered
  have lowSum : lowSuccess * highTotal + lowFailure * highTotal = common := by
    rw [← Nat.add_mul]
  have highSum : highSuccess * lowTotal + highFailure * lowTotal = common := by
    rw [← Nat.add_mul]
    exact Nat.mul_comm highTotal lowTotal
  have positive : 0 < common := Nat.mul_pos lowPositive highPositive
  have highWithin : highSuccess * lowTotal ≤ common := by omega
  have lowComplement : common - lowSuccess * highTotal = lowFailure * highTotal := by omega
  have highComplement : common - highSuccess * lowTotal = highFailure * lowTotal := by omega
  have monotone := upperTail_monotone_success trials cutoff common positive cross highWithin
  rw [lowComplement, highComplement, upperTail_scale _ _ _ _ highPositive,
    upperTail_scale _ _ _ _ lowPositive] at monotone
  exact monotone

/-- Compute the audited numerator from factorials, avoiding the branching
    Pascal recursion when the kernel evaluates a concrete retained roster. -/
def upperTailNumeratorFactorial (trials cutoff success failure : ℕ) : ℕ :=
  let numerator := trials.factorial
  ∑ k ∈ (Finset.range (trials + 1)).filter (cutoff ≤ ·),
    success ^ k * failure ^ (trials - k) * (numerator / (k.factorial * (trials - k).factorial))

theorem upperTailNumeratorFactorial_eq (trials cutoff success failure : ℕ) :
    upperTailNumeratorFactorial trials cutoff success failure = upperTailNumerator trials cutoff success failure := by
  unfold upperTailNumeratorFactorial upperTailNumerator
  apply Finset.sum_congr rfl
  intro k present
  have within : k ≤ trials := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp present).1)
  rw [binomialMass, Nat.choose_eq_factorial_div_factorial within]

#print axioms upperTailNumerator_zeroCutoff
#print axioms upperTailNumerator_le_total
#print axioms upperTailAtMost_exact
#print axioms upperTailNumerator_succ
#print axioms upperTail_succ
#print axioms upperTail_antitone_cutoff
#print axioms upperTail_zeroCutoff
#print axioms upperTail_monotone_success
#print axioms upperTail_scale
#print axioms upperTail_monotone_probability
#print axioms upperTailNumeratorFactorial_eq

end GeoLean.Validation.AssemblageObservation

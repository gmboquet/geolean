import GeoLean.Validation.AssemblageBinomialTail

/-! Verified boundary cases for inversion of the exact binomial tail on
the registered dyadic grid. -/
namespace GeoLean.Validation.AssemblageObservation

theorem upperTail_zeroSuccess (trials cutoff failureWeight : ℕ)
    (positiveCutoff : 0 < cutoff) (positiveFailure : 0 < failureWeight) :
    upperTail trials cutoff 0 failureWeight = 0 := by
  have positiveTotal : 0 < 0 + failureWeight := by simpa using positiveFailure
  induction trials generalizing cutoff with
  | zero =>
    cases cutoff with
    | zero => omega
    | succ cutoff => simp [upperTail, upperTailNumerator, Rat.divInt_eq_div]
  | succ trials ih =>
    cases cutoff with
    | zero => omega
    | succ cutoff =>
      rw [upperTail_succ _ _ _ _ positiveTotal, ih _ positiveCutoff]
      simp

theorem upperTail_fullSuccess (trials cutoff successWeight : ℕ)
    (attainable : cutoff ≤ trials) (positiveSuccess : 0 < successWeight) :
    upperTail trials cutoff successWeight 0 = 1 := by
  have positiveTotal : 0 < successWeight + 0 := by simpa using positiveSuccess
  have positiveRational : 0 < (successWeight : ℚ) := by exact_mod_cast positiveSuccess
  induction trials generalizing cutoff with
  | zero =>
    have excluded : cutoff = 0 := Nat.eq_zero_of_le_zero attainable
    rw [excluded, upperTail_zeroCutoff _ _ _ positiveTotal]
  | succ trials ih =>
    cases cutoff with
    | zero => exact upperTail_zeroCutoff _ _ _ positiveTotal
    | succ cutoff =>
      rw [upperTail_succ _ _ _ _ positiveTotal, ih _ (Nat.le_of_succ_le_succ attainable)]
      simp only [Nat.add_zero, Nat.cast_zero, zero_div, zero_mul, add_zero, mul_one]
      exact div_self (ne_of_gt positiveRational)

def dyadicTailAtMost (trials cutoff bits : ℕ) (risk : ℚ) (point : ℕ) : Bool :=
  upperTailAtMost trials cutoff point (2 ^ bits - point) risk

private theorem dyadicTotal_positive {bits point : ℕ} (within : point ≤ 2 ^ bits) :
    0 < point + (2 ^ bits - point) := by
  rw [Nat.add_sub_of_le within]
  positivity

theorem dyadicTailAtMost_exact (trials cutoff bits : ℕ) (risk : ℚ) {point : ℕ}
    (within : point ≤ 2 ^ bits) :
    dyadicTailAtMost trials cutoff bits risk point = true ↔
      upperTail trials cutoff point (2 ^ bits - point) ≤ risk :=
  upperTailAtMost_exact trials cutoff point (2 ^ bits - point) risk (dyadicTotal_positive within)

theorem dyadicTailAtMost_zeroCutoff (trials bits : ℕ) {risk : ℚ} {point : ℕ}
    (within : point ≤ 2 ^ bits) (riskBelowOne : risk < 1) :
    dyadicTailAtMost trials 0 bits risk point = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  have bound := (dyadicTailAtMost_exact trials 0 bits risk within).mp accepted
  rw [upperTail_zeroCutoff _ _ _ (dyadicTotal_positive within)] at bound
  exact (not_le_of_gt riskBelowOne) bound

structure DyadicBracket (trials cutoff bits : ℕ) (risk : ℚ) where
  low : ℕ
  high : ℕ
  ordered : low < high
  bounded : high ≤ 2 ^ bits
  accepts_low : dyadicTailAtMost trials cutoff bits risk low = true
  rejects_high : dyadicTailAtMost trials cutoff bits risk high = false

def initialDyadicBracket {trials cutoff bits : ℕ} {risk : ℚ}
    (positiveCutoff : 0 < cutoff) (attainable : cutoff ≤ trials)
    (positiveRisk : 0 < risk) (riskBelowOne : risk < 1) :
    DyadicBracket trials cutoff bits risk where
  low := 0
  high := 2 ^ bits
  ordered := by positivity
  bounded := le_rfl
  accepts_low := by
    apply (dyadicTailAtMost_exact trials cutoff bits risk (Nat.zero_le _)).mpr
    rw [Nat.sub_zero, upperTail_zeroSuccess _ _ _ positiveCutoff (by positivity)]
    exact positiveRisk.le
  rejects_high := by
    apply Bool.eq_false_iff.mpr
    intro accepted
    have bound := (dyadicTailAtMost_exact trials cutoff bits risk le_rfl).mp accepted
    rw [Nat.sub_self, upperTail_fullSuccess _ _ _ attainable (by positivity)] at bound
    exact (not_le_of_gt riskBelowOne) bound

#print axioms upperTail_zeroSuccess
#print axioms upperTail_fullSuccess
#print axioms dyadicTailAtMost_exact
#print axioms dyadicTailAtMost_zeroCutoff
#print axioms initialDyadicBracket

end GeoLean.Validation.AssemblageObservation

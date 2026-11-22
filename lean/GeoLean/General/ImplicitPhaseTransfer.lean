import GeoLean.Analysis

/-! One exact backward Euler step for transfer between two phase reservoirs. -/
namespace GeoLean.General.ImplicitPhaseTransfer

@[ext]
structure Mass where
  donor : ℚ
  recipient : ℚ
  deriving DecidableEq

def Mass.Nonnegative (mass : Mass) : Prop := 0 ≤ mass.donor ∧ 0 ≤ mass.recipient
def Mass.total (mass : Mass) : ℚ := mass.donor + mass.recipient

instance (mass : Mass) : Decidable mass.Nonnegative := by
  unfold Mass.Nonnegative
  infer_instance

structure Step where
  before : Mass
  start : ℚ
  finish : ℚ
  rate : ℚ
  deriving DecidableEq

def Step.Admissible (step : Step) : Prop :=
  step.before.Nonnegative ∧ step.start < step.finish ∧ 0 ≤ step.rate

instance (step : Step) : Decidable step.Admissible := by
  unfold Step.Admissible
  infer_instance

def Step.denominator (step : Step) : ℚ := 1 + (step.finish - step.start) * step.rate

theorem Step.denominator_ge_one {step : Step} (admitted : step.Admissible) :
    1 ≤ step.denominator := by
  have transfer_nonnegative := mul_nonneg (sub_nonneg.mpr admitted.2.1.le) admitted.2.2
  simp [Step.denominator, transfer_nonnegative]

theorem Step.denominator_positive {step : Step} (admitted : step.Admissible) :
    0 < step.denominator :=
  zero_lt_one.trans_le (step.denominator_ge_one admitted)

def Step.exact (step : Step) : Mass :=
  let donor := step.before.donor / step.denominator
  ⟨donor, step.before.total - donor⟩

def Step.Equation (step : Step) (after : Mass) : Prop :=
  step.denominator * after.donor = step.before.donor ∧ after.total = step.before.total

theorem Step.exact_equation {step : Step} (admitted : step.Admissible) :
    step.Equation step.exact := by
  constructor
  · change step.denominator * (step.before.donor / step.denominator) = step.before.donor
    rw [mul_comm, div_mul_cancel₀ _ (step.denominator_positive admitted).ne']
  · simp only [Mass.total, Step.exact]
    ring

theorem Step.exact_nonnegative {step : Step} (admitted : step.Admissible) :
    step.exact.Nonnegative := by
  have positive := step.denominator_positive admitted
  have donorBound : step.before.donor / step.denominator ≤ step.before.donor :=
    (div_le_iff₀ positive).mpr (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (step.denominator_ge_one admitted) admitted.1.1)
  exact ⟨div_nonneg admitted.1.1 positive.le,
    sub_nonneg.mpr (donorBound.trans (le_add_of_nonneg_right admitted.1.2))⟩

theorem Step.unique_update {step : Step} (admitted : step.Admissible) :
    ∃! after, step.Equation after := by
  refine ⟨step.exact, step.exact_equation admitted, ?_⟩
  intro after solved
  have donorExact : after.donor = step.exact.donor := by
    apply (eq_div_iff (step.denominator_positive admitted).ne').mpr
    simpa only [mul_comm] using solved.1
  have sameTotal := solved.2.trans (step.exact_equation admitted).2.symm
  unfold Mass.total at sameTotal
  ext
  · exact donorExact
  · linarith

def Step.residual (step : Step) (candidate : Mass) : ℚ :=
  step.denominator * candidate.donor - step.before.donor

def Step.CandidateValid (step : Step) (candidate : Mass) (tolerance : ℚ) : Prop :=
  step.Admissible ∧ candidate.Nonnegative ∧ candidate.total = step.before.total ∧
    |step.residual candidate| ≤ tolerance

instance (step : Step) (candidate : Mass) (tolerance : ℚ) :
    Decidable (step.CandidateValid candidate tolerance) := by
  unfold Step.CandidateValid
  infer_instance

structure CheckedCandidate (step : Step) (candidate : Mass) (tolerance : ℚ) : Type where
  valid : step.CandidateValid candidate tolerance

def CheckedCandidate.check (step : Step) (candidate : Mass) (tolerance : ℚ) :
    Option (CheckedCandidate step candidate tolerance) :=
  if valid : step.CandidateValid candidate tolerance then some ⟨valid⟩ else none

theorem CheckedCandidate.check_accepts {step candidate tolerance} :
    (check step candidate tolerance).isSome = true ↔ step.CandidateValid candidate tolerance := by
  unfold check
  split <;> simp_all

theorem CheckedCandidate.phase_error {step candidate tolerance}
    (checked : CheckedCandidate step candidate tolerance) :
    |candidate.donor - step.exact.donor| ≤ tolerance / step.denominator ∧
      |candidate.recipient - step.exact.recipient| ≤ tolerance / step.denominator := by
  obtain ⟨admitted, _, conserved, bounded⟩ := checked.valid
  have exact := step.exact_equation admitted
  have positive := step.denominator_positive admitted
  have scaled : step.residual candidate = step.denominator * (candidate.donor - step.exact.donor) := by
    rw [Step.residual, ← exact.1]
    ring
  have donorBound : |candidate.donor - step.exact.donor| ≤ tolerance / step.denominator := by
    apply (le_div_iff₀ positive).mpr
    simpa only [scaled, abs_mul, abs_of_pos positive, mul_comm] using bounded
  have sameTotal := conserved.trans exact.2.symm
  unfold Mass.total at sameTotal
  have recipientError : candidate.recipient - step.exact.recipient = -(candidate.donor - step.exact.donor) := by
    linarith
  exact ⟨donorBound, by simpa only [recipientError, abs_neg] using donorBound⟩

#print axioms Step.denominator_ge_one
#print axioms Step.exact_equation
#print axioms Step.exact_nonnegative
#print axioms Step.unique_update
#print axioms CheckedCandidate.check_accepts
#print axioms CheckedCandidate.phase_error

end GeoLean.General.ImplicitPhaseTransfer

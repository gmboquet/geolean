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

#print axioms Step.denominator_ge_one
#print axioms Step.exact_equation
#print axioms Step.exact_nonnegative
#print axioms Step.unique_update

end GeoLean.General.ImplicitPhaseTransfer

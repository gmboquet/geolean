import GeoLean.Analysis
import GeoLean.General.ScientificTypes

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

/-- Propagate a preceding state error and the new residual through the same implicit step. -/
theorem CheckedCandidate.propagated_phase_error {step candidate tolerance}
    (checked : CheckedCandidate step candidate tolerance) (reference : Mass)
    (referenceNonnegative : reference.Nonnegative) (sameTotal : reference.total = step.before.total) :
    let rebased := {step with before := reference}
    let radius := (tolerance + |step.before.donor - reference.donor|) / step.denominator
    |candidate.donor - rebased.exact.donor| ≤ radius ∧
      |candidate.recipient - rebased.exact.recipient| ≤ radius := by
  let rebased := {step with before := reference}
  change |candidate.donor - rebased.exact.donor| ≤
      (tolerance + |step.before.donor - reference.donor|) / step.denominator ∧
    |candidate.recipient - rebased.exact.recipient| ≤
      (tolerance + |step.before.donor - reference.donor|) / step.denominator
  have positive := step.denominator_positive checked.valid.1
  have referenceAdmitted : rebased.Admissible := ⟨referenceNonnegative, checked.valid.1.2⟩
  have gap : |step.exact.donor - rebased.exact.donor| =
      |step.before.donor - reference.donor| / step.denominator := by
    change |step.before.donor / step.denominator - reference.donor / step.denominator| = _
    rw [← sub_div, abs_div, abs_of_pos positive]
  have donor : |candidate.donor - rebased.exact.donor| ≤
      (tolerance + |step.before.donor - reference.donor|) / step.denominator := calc
    _ ≤ |candidate.donor - step.exact.donor| + |step.exact.donor - rebased.exact.donor| := abs_sub_le _ _ _
    _ ≤ tolerance / step.denominator + |step.before.donor - reference.donor| / step.denominator :=
      add_le_add checked.phase_error.1 gap.le
    _ = _ := (add_div _ _ _).symm
  have total : candidate.total = rebased.exact.total :=
    checked.valid.2.2.1.trans (sameTotal.symm.trans (rebased.exact_equation referenceAdmitted).2.symm)
  have recipient : candidate.recipient - rebased.exact.recipient = -(candidate.donor - rebased.exact.donor) := by
    unfold Mass.total at total
    linarith
  exact ⟨donor, by simpa only [recipient, abs_neg] using donor⟩

structure Switch where
  source : SourceIndex
  clock : SourceIndex
  time : ℚ
  priorRegime : SourceIndex
  followingRegime : SourceIndex
  deriving DecidableEq

structure ScheduledStep where
  source : SourceIndex
  clock : SourceIndex
  regime : SourceIndex
  step : Step
  tolerance : ℚ
  switches : List Switch
  deriving DecidableEq

/-- One fixed-rate step cannot cross a scheduled change. Boundary events must name its regime. -/
def ScheduledStep.ValidSwitches (request : ScheduledStep) : Prop :=
  request.switches.Pairwise (fun first second => first.time < second.time ∧ first.source ≠ second.source) ∧
  ∀ registered ∈ request.switches,
    registered.clock = request.clock ∧ registered.priorRegime ≠ registered.followingRegime ∧
    (registered.time ≤ request.step.start ∨ request.step.finish ≤ registered.time) ∧
    (registered.time = request.step.start → registered.followingRegime = request.regime) ∧
    (registered.time = request.step.finish → registered.priorRegime = request.regime)

instance (request : ScheduledStep) : Decidable request.ValidSwitches := by
  unfold ScheduledStep.ValidSwitches
  infer_instance

structure CheckedScheduledStep (selected submitted : ScheduledStep) (candidate : Mass) where
  selection_exact : submitted = selected
  switches_valid : selected.ValidSwitches
  candidate_checked : CheckedCandidate selected.step candidate selected.tolerance

def CheckedScheduledStep.check (selected submitted : ScheduledStep) (candidate : Mass) :
    Option (CheckedScheduledStep selected submitted candidate) :=
  if exactRoster : submitted = selected ∧ selected.ValidSwitches then
    (CheckedCandidate.check selected.step candidate selected.tolerance).map fun checked =>
      ⟨exactRoster.1, exactRoster.2, checked⟩
  else none

theorem CheckedScheduledStep.check_accepts {selected submitted candidate} :
    (check selected submitted candidate).isSome = true ↔
      (submitted = selected ∧ selected.ValidSwitches) ∧ selected.step.CandidateValid candidate selected.tolerance := by
  unfold check
  by_cases matching : submitted = selected ∧ selected.ValidSwitches
  · simp [matching, CheckedCandidate.check_accepts]
  · simp [matching]

theorem CheckedScheduledStep.no_interior_switch {selected submitted candidate}
    (checked : CheckedScheduledStep selected submitted candidate) (registered : Switch)
    (member : registered ∈ selected.switches) :
    ¬ (selected.step.start < registered.time ∧ registered.time < selected.step.finish) := by
  rintro ⟨afterStart, beforeFinish⟩
  obtain ⟨_, _, outside, _, _⟩ := checked.switches_valid.2 registered member
  exact outside.elim (not_le_of_gt afterStart) (not_le_of_gt beforeFinish)

#print axioms Step.denominator_ge_one
#print axioms Step.exact_equation
#print axioms Step.exact_nonnegative
#print axioms Step.unique_update
#print axioms CheckedCandidate.check_accepts
#print axioms CheckedCandidate.phase_error
#print axioms CheckedCandidate.propagated_phase_error
#print axioms CheckedScheduledStep.check_accepts
#print axioms CheckedScheduledStep.no_interior_switch

end GeoLean.General.ImplicitPhaseTransfer

import GeoLean.Validation.CalibratedPredictionComposition
import GeoLean.Statistics.DependentRiskSource

/-! Preserve the empirical calibration, paired-error and eligibility
events on one selected law. An independent physical discrepancy premise
extends the numerical envelope on that same execution. -/
namespace GeoLean.Validation.CalibratedPredictionRisk

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.DependentRiskSource
open CalibratedPredictionComposition (Errors)
open MeasureTheory Set

structure Roles where
  calibration : SourceIndex
  contrast : SourceIndex
  eligibility : SourceIndex
  deriving DecidableEq

def Roles.uses (roles : Roles) : List SourceIndex :=
  [roles.calibration, roles.contrast, roles.eligibility]

structure Budget where
  calibration : ℚ
  contrast : ℚ
  physical : ℚ
  deriving DecidableEq

def Budget.total (budget : Budget) : ℚ :=
  budget.calibration + budget.contrast + budget.physical

def Budget.Valid (budget : Budget) : Prop :=
  0 ≤ budget.calibration ∧ 0 ≤ budget.contrast ∧ 0 ≤ budget.physical

instance (budget : Budget) : Decidable budget.Valid := by
  unfold Budget.Valid
  infer_instance

variable {Ω : Type*} [MeasurableSpace Ω] {declared : Declaration}

structure EmpiricalApplication (selected : Interpretation (Ω := Ω) declared) (roles : Roles) (budget : Budget) where
  errors : Errors Ω
  physicalCorrection : Ω → ℝ
  targetError : Ω → ℝ
  eligible : Set Ω
  alignment : ∀ sample, targetError sample = errors.prediction sample + physicalCorrection sample
  calibration_error : ∀ sample ∉ selected.event roles.calibration,
    |errors.calibration sample| ≤ (budget.calibration : ℝ)
  contrast_error : ∀ sample ∉ selected.event roles.contrast,
    |errors.contrast sample| ≤ (budget.contrast : ℝ)
  selected_block : ∀ sample ∉ selected.event roles.eligibility, sample ∈ eligible
  measurable_target : Measurable targetError
  measurable_eligible : MeasurableSet eligible

structure Application (selected : Interpretation (Ω := Ω) declared) (roles : Roles) (budget : Budget)
    extends EmpiricalApplication selected roles budget where
  physical_discrepancy : ∀ sample, |physicalCorrection sample| ≤ (budget.physical : ℝ)

variable {selected : Interpretation (Ω := Ω) declared} {roles : Roles} {budget : Budget}

def Application.success (run : Application selected roles budget) : Set Ω :=
  run.eligible ∩ {sample | |run.targetError sample| ≤ (budget.total : ℝ)}

theorem Application.success_measurable (run : Application selected roles budget) : MeasurableSet run.success :=
  run.measurable_eligible.inter (measurableSet_le run.measurable_target.abs measurable_const)

theorem eligible_execution_enclosed (exact : declared.uses = roles.uses) (run : Application selected roles budget) :
    (eventUnion selected.event declared.uses)ᶜ ⊆ run.success := by
  intro sample unaffected
  have good {original : SourceIndex} (used : original ∈ roles.uses) : sample ∉ selected.event original := by
    intro failed
    exact unaffected ⟨original, exact.symm ▸ used, failed⟩
  have calibrated := run.calibration_error sample (good (by simp [Roles.uses]))
  have paired := run.contrast_error sample (good (by simp [Roles.uses]))
  have eligible := run.selected_block sample (good (by simp [Roles.uses]))
  have physical := run.physical_discrepancy sample
  have prediction : run.errors.prediction sample = run.errors.calibration sample + run.errors.contrast sample := by
    change _ = _ + (run.errors.prediction sample - run.errors.calibration sample)
    ring
  refine ⟨eligible, ?_⟩
  change |run.targetError sample| ≤ (budget.total : ℝ)
  rw [run.alignment, prediction, Budget.total, Rat.cast_add, Rat.cast_add]
  calc
    _ ≤ |run.errors.calibration sample + run.errors.contrast sample| + |run.physicalCorrection sample| := abs_add_le _ _
    _ ≤ (|run.errors.calibration sample| + |run.errors.contrast sample|) + |run.physicalCorrection sample| :=
      add_le_add_right (abs_add_le _ _) _
    _ ≤ _ := add_le_add (add_le_add calibrated paired) physical

theorem conditional_joint_coverage (exact : declared.uses = roles.uses) (valid : declared.Valid)
    (run : Application selected roles budget) :
    1 - (declared.total : ℝ) ≤ selected.law.real run.success := by
  letI := selected.probability
  exact (declared.dependent_success valid selected).trans
    (measureReal_mono (eligible_execution_enclosed exact run))

#print axioms Application.success_measurable
#print axioms eligible_execution_enclosed
#print axioms conditional_joint_coverage

end GeoLean.Validation.CalibratedPredictionRisk

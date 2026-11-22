import GeoLean.General.ScientificTypes
import GeoLean.Statistics.ConformalSource

/-! Source-indexed split-conformal roles and conditional exchangeable coverage. -/
namespace GeoLean.Statistics.SplitConformalSource

open GeoLean.General (SourceIndex)
open GeoLean.Scientific.Measures (Value)
open MeasureTheory

structure Split where
  law : SourceIndex
  predictor : SourceIndex
  training : List SourceIndex
  calibration : List SourceIndex
  test : SourceIndex
  deriving DecidableEq

def Split.Valid (split : Split) (calibrationCount : ℕ) : Prop :=
  split.calibration.length = calibrationCount ∧ ((split.training ++ split.calibration) ++ [split.test]).Nodup

instance (split : Split) (calibrationCount : ℕ) : Decidable (split.Valid calibrationCount) := by
  unfold Split.Valid
  infer_instance

theorem Split.disjoint_roles {split : Split} {calibrationCount : ℕ}
    (valid : split.Valid calibrationCount) :
    split.training.Disjoint split.calibration ∧ split.test ∉ split.training ++ split.calibration := by
  have roles := List.nodup_append.mp valid.2
  exact ⟨List.disjoint_of_nodup_append roles.1,
    fun reused => roles.2.2 split.test reused split.test (by simp) rfl⟩

structure Declaration where
  split : Split
  procedure : Conformal.Claim
  deriving DecidableEq

structure RiskReport where
  declaration : Declaration
  failureUpper : ℚ

structure RiskCertificate (selected : Declaration) (reported : RiskReport) : Type where
  exact_scope : reported.declaration = selected
  roles : selected.split.Valid selected.procedure.calibration
  admissible : Conformal.Valid selected.procedure
  risk_exact : reported.failureUpper = selected.procedure.risk

inductive Failure where
  | scopeMismatch
  | roleMismatch
  | invalidProcedure
  | riskMismatch
  deriving DecidableEq, Repr

def checkRisk (selected : Declaration) (reported : RiskReport) : Except Failure (RiskCertificate selected reported) :=
  if scope : reported.declaration = selected then
    if roles : selected.split.Valid selected.procedure.calibration then
      if valid : Conformal.Valid selected.procedure then
        if risk : reported.failureUpper = selected.procedure.risk then
          .ok ⟨scope, roles, valid, risk⟩
        else .error .riskMismatch
      else .error .invalidProcedure
    else .error .roleMismatch
  else .error .scopeMismatch

structure Interpretation {Ω : Type} [MeasurableSpace Ω] (selected : Declaration) where
  split : Split
  exact_scope : split = selected.split
  law : Measure Ω
  probability : IsProbabilityMeasure law
  response : Conformal.Index selected.procedure → Ω → Value selected.procedure.outputType ℝ
  predictor : Conformal.Index selected.procedure → Ω → Value selected.procedure.outputType ℝ
  numerical : Conformal.Index selected.procedure → Ω → Value selected.procedure.outputType ℝ
  measurable_scores : AEMeasurable (fun ω i => |(response i ω).value - (predictor i ω).value|) law
  exchangeable_scores : Conformal.Exchangeable
    (law.map (fun ω i => |(response i ω).value - (predictor i ω).value|))
  calibration_error : ∀ j ω, j ≠ selected.procedure.test →
    |(numerical j ω).value - (predictor j ω).value| ≤ (selected.procedure.calibrationError : ℝ)
  test_error : ∀ ω, |(numerical selected.procedure.test ω).value - (predictor selected.procedure.test ω).value| ≤
    (selected.procedure.testError : ℝ)

noncomputable def Interpretation.failure {Ω : Type} [MeasurableSpace Ω] {selected : Declaration}
    (meaning : Interpretation (Ω := Ω) selected) : Set Ω :=
  {ω | selected.procedure.rank ≤ Conformal.numericalCount
    (fun j => |(meaning.response j ω).value - (meaning.numerical j ω).value|)
    selected.procedure.test selected.procedure.calibrationError selected.procedure.testError}

theorem RiskCertificate.conditional_coverage {Ω : Type} [MeasurableSpace Ω]
    {selected : Declaration} {reported : RiskReport} (proof : RiskCertificate selected reported)
    (meaning : Interpretation (Ω := Ω) selected) :
    meaning.law.real meaning.failure ≤ (reported.failureUpper : ℝ) := by
  letI := meaning.probability
  rw [proof.risk_exact]
  exact Conformal.coverage selected.procedure proof.admissible meaning.law meaning.response meaning.predictor
    meaning.numerical meaning.measurable_scores meaning.exchangeable_scores meaning.calibration_error meaning.test_error

structure CalibrationScore where
  original : SourceIndex
  residual : ℚ
  deriving DecidableEq

inductive Region where
  | full
  | interval (lower upper : ℚ)
  deriving DecidableEq

def Region.Contains : Region → ℝ → Prop
  | .full, _ => True
  | .interval lower upper, value => (lower : ℝ) ≤ value ∧ value ≤ (upper : ℝ)

structure ObservedReport where
  declaration : Declaration
  calibration : List CalibrationScore
  cutoff : Option ℚ
  center : ℚ
  region : Region

def ObservedReport.cutoffClaim (report : ObservedReport) (procedure : Conformal.Claim) : ConformalCutoff.Claim :=
  ⟨procedure, report.calibration.map CalibrationScore.residual, report.cutoff⟩

def ObservedReport.prediction (report : ObservedReport) (procedure : Conformal.Claim) : Region :=
  match report.cutoff with
  | none => .full
  | some cutoff =>
    let radius := cutoff + procedure.calibrationError + procedure.testError
    .interval (report.center - radius) (report.center + radius)

structure ObservedCertificate (selected : Declaration) (report : ObservedReport) : Type where
  exact_scope : report.declaration = selected
  roles : selected.split.Valid selected.procedure.calibration
  original_calibration : report.calibration.map CalibrationScore.original = selected.split.calibration
  cutoff_valid : ConformalCutoff.Valid (report.cutoffClaim selected.procedure)
  region_exact : report.region = report.prediction selected.procedure

inductive ObservedFailure where
  | scopeMismatch
  | roleMismatch
  | calibrationMismatch
  | cutoffMismatch
  | regionMismatch
  deriving DecidableEq, Repr

def checkObserved (selected : Declaration) (report : ObservedReport) :
    Except ObservedFailure (ObservedCertificate selected report) :=
  if scope : report.declaration = selected then
    if roles : selected.split.Valid selected.procedure.calibration then
      if calibration : report.calibration.map CalibrationScore.original = selected.split.calibration then
        if cutoff : ConformalCutoff.Valid (report.cutoffClaim selected.procedure) then
          if region : report.region = report.prediction selected.procedure then
            .ok ⟨scope, roles, calibration, cutoff, region⟩
          else .error .regionMismatch
        else .error .cutoffMismatch
      else .error .calibrationMismatch
    else .error .roleMismatch
  else .error .scopeMismatch

theorem ObservedCertificate.observed_region {selected : Declaration} {report : ObservedReport}
    (checked : ObservedCertificate selected report) (response : ℝ) :
    report.region.Contains response ↔
      ¬ (selected.procedure.rank ≤ Conformal.numericalCount
        ((report.cutoffClaim selected.procedure).vector |response - (report.center : ℝ)|)
        selected.procedure.test selected.procedure.calibrationError selected.procedure.testError) := by
  rw [checked.region_exact]
  unfold ObservedReport.prediction
  cases cutoff : report.cutoff with
  | none =>
    have characterized := (ConformalCutoff.sound _ checked.cutoff_valid).2.1 |response - (report.center : ℝ)|
    have missing : (report.cutoffClaim selected.procedure).cutoff = none := cutoff
    rw [missing] at characterized
    change True ↔ _
    exact ⟨fun _ => fun failure => characterized.mp failure, fun _ => trivial⟩
  | some value =>
    have original : (report.cutoffClaim selected.procedure).cutoff = some value := cutoff
    have characterized := ConformalCutoff.interval_characterization _ checked.cutoff_valid value original
      (⟨(report.center : ℝ)⟩ : Value selected.procedure.outputType ℝ) ⟨response⟩
    simpa only [Region.Contains, Rat.cast_sub, Rat.cast_add] using characterized.symm

#print axioms Split.disjoint_roles
#print axioms RiskCertificate.conditional_coverage
#print axioms ObservedCertificate.observed_region

end GeoLean.Statistics.SplitConformalSource

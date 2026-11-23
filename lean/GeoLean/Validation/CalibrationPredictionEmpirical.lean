import GeoLean.Validation.CalibrationPredictionOriginals
import GeoLean.Validation.CalibratedPredictionRisk

/-! Reopen the separately selected empirical law, failure events and
marginal warrants of the selected calibration and prediction study. -/
namespace GeoLean.Validation.CalibrationPredictionEmpirical

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.DependentRiskSource
open GeoLean.Wire (Limits)
open SharedBiasOriginals (Document)
open CalibratedPredictionRisk (Application Budget Roles)
open CalibrationPredictionOriginals (Study)
open MeasureTheory

structure Selection where
  request : SourceIndex
  report : SourceIndex
  roles : Roles
  maximumRisk : ℚ
  deriving DecidableEq

structure MarginalOriginals where
  event : Document
  warrant : Document

def MarginalOriginals.references (originals : MarginalOriginals) : SourceIndex × SourceIndex :=
  (originals.event.measured, originals.warrant.measured)

def MarginalOriginals.Valid (originals : MarginalOriginals) : Prop :=
  originals.event.Binds originals.event.measured ∧ originals.warrant.Binds originals.warrant.measured ∧
    originals.event.measured.digest ≠ originals.warrant.measured.digest

instance (originals : MarginalOriginals) : Decidable originals.Valid := by
  unfold MarginalOriginals.Valid
  infer_instance

structure Originals where
  request : Document
  report : Document
  marginals : List MarginalOriginals

def Originals.BindsMarginals (originals : Originals) (declared : Declaration) : Prop :=
  originals.marginals.map MarginalOriginals.references = declared.marginals.map (fun row => (row.event, row.warrant)) ∧
    (∀ marginal ∈ originals.marginals, marginal.Valid) ∧ (declared.events.map SourceIndex.digest).Nodup

instance (originals : Originals) (declared : Declaration) : Decidable (originals.BindsMarginals declared) := by
  unfold Originals.BindsMarginals
  infer_instance

structure Certificate (selected : Selection) (study : Study) (originals : Originals) (limits : Limits) where
  risk : OriginalCertificate originals.request.contents originals.report.contents limits
  exact_originals : originals.request.Binds selected.request ∧ originals.report.Binds selected.report
  law_exact : risk.selected.law = study.selection.identity.jointLaw
  scope_exact : risk.selected.uses = selected.roles.uses
  risk_ceiling : risk.selected.maximumRisk = selected.maximumRisk
  marginal_originals : originals.BindsMarginals risk.selected

inductive Failure
  | originalMismatch
  | riskRejected (reason : GeoLean.Statistics.DependentRiskSource.Failure)
  | lawMismatch
  | eventRosterMismatch
  | riskCeilingMismatch
  | marginalOriginalMismatch
  deriving DecidableEq, Repr

private def require (condition : Prop) [Decidable condition] (failure : Failure) :
    Except Failure (PLift condition) :=
  if holds : condition then .ok ⟨holds⟩ else .error failure

def replay (selected : Selection) (study : Study) (originals : Originals) (limits : Limits) :
    Except Failure (Certificate selected study originals limits) := do
  let identities ← require (originals.request.Binds selected.request ∧ originals.report.Binds selected.report) .originalMismatch
  let risk ← (GeoLean.Statistics.DependentRiskSource.replay originals.request.contents originals.report.contents limits)
    |>.mapError .riskRejected
  let law ← require (risk.selected.law = study.selection.identity.jointLaw) .lawMismatch
  let roles ← require (risk.selected.uses = selected.roles.uses) .eventRosterMismatch
  let cap ← require (risk.selected.maximumRisk = selected.maximumRisk) .riskCeilingMismatch
  let marginals ← require (originals.BindsMarginals risk.selected) .marginalOriginalMismatch
  return ⟨risk, identities.down, law.down, roles.down, cap.down, marginals.down⟩

theorem Certificate.original_event_warrant {selected study originals limits}
    (checked : Certificate selected study originals limits) {marginal : Marginal}
    (used : marginal ∈ checked.risk.selected.marginals) :
    ∃ original ∈ originals.marginals, original.event.Binds marginal.event ∧ original.warrant.Binds marginal.warrant := by
  have present : (marginal.event, marginal.warrant) ∈
      checked.risk.selected.marginals.map (fun row => (row.event, row.warrant)) :=
    List.mem_map.mpr ⟨marginal, used, rfl⟩
  obtain ⟨original, retained, exact⟩ := List.mem_map.mp (checked.marginal_originals.1.symm ▸ present)
  have valid := checked.marginal_originals.2.1 original retained
  have event : original.event.measured = marginal.event := congrArg Prod.fst exact
  have warrant : original.warrant.measured = marginal.warrant := congrArg Prod.snd exact
  exact ⟨original, retained, event ▸ valid.1, warrant ▸ valid.2.1⟩

theorem Certificate.scoped_coverage {selected study originals limits} {Ω : Type*} [MeasurableSpace Ω]
    (checked : Certificate selected study originals limits)
    (interpretation : Interpretation (Ω := Ω) checked.risk.selected) {budget : Budget}
    (run : Application interpretation selected.roles budget) :
    (checked.risk.packet.report.successLower : ℝ) ≤ interpretation.law.real run.success := by
  rw [checked.risk.checked.exact_report]
  simpa [Declaration.report, Rat.cast_sub] using
    CalibratedPredictionRisk.conditional_joint_coverage checked.scope_exact checked.risk.checked.valid run

#print axioms Certificate.original_event_warrant
#print axioms Certificate.scoped_coverage

end GeoLean.Validation.CalibrationPredictionEmpirical

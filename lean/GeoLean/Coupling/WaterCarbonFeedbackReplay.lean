import GeoLean.Coupling.WaterCarbonFeedbackBalance

/-! Assemble the selected original Water–Carbon files and replay the complete
conditional balance and measured-control decision. The host authentically
selects the pins, measures the input bytes and supplies custody and signature
evidence. This checker compares the report with a fresh replay. -/
namespace GeoLean.Coupling.WaterCarbonFeedbackReplay

open GeoLean.Coupling.WaterCarbonFeedbackOriginals (Original Approved)
open GeoLean.Coupling.WaterCarbonFeedbackRuns (Registered RealPoint)
open GeoLean.Coupling.WaterCarbonFeedbackStability (Checked)
open GeoLean.Coupling.WaterCarbonFeedbackStock (State Trial)
open GeoLean.Validation.RegisteredAllowanceCriteria (Decision)
open GeoLean.Wire (Limits)

structure RunOriginals where
  request : Original
  trajectory : Original

structure ControlOriginals where
  run : RunOriginals
  selection : Original
  measurement : Original

structure Originals where
  protocol : Original
  configuration : Original
  model : Original
  baseline : RunOriginals
  water : ControlOriginals
  carbon : ControlOriginals
  stock : WaterCarbonFeedbackLedger.Originals

structure RunPins where
  request : String
  trajectory : String

structure ControlApproval where
  run : RunPins
  field : Approved

structure Approval where
  transfer : String
  receiver : String
  protocol : String
  configuration : String
  model : String
  baseline : RunPins
  water : ControlApproval
  carbon : ControlApproval
  stock : WaterCarbonFeedbackLedger.Pins

private def RunOriginals.pins (run : RunOriginals) : List String :=
  [run.request.measuredDigest, run.trajectory.measuredDigest]

private def ControlOriginals.pins (control : ControlOriginals) : List String :=
  control.run.pins ++ [control.selection.measuredDigest, control.measurement.measuredDigest]

def Originals.pins (sources : Originals) : List String :=
  [sources.protocol.measuredDigest, sources.configuration.measuredDigest, sources.model.measuredDigest] ++
    sources.baseline.pins ++ sources.water.pins ++ sources.carbon.pins ++
    [sources.stock.receiver.measuredDigest, sources.stock.candidate.measuredDigest, sources.stock.output.measuredDigest]

private def RunPins.pins (run : RunPins) : List String := [run.request, run.trajectory]

private def ControlApproval.pins (control : ControlApproval) : List String :=
  control.run.pins ++ [control.field.selection, control.field.measurement]

def Approval.pins (approved : Approval) : List String :=
  [approved.protocol, approved.configuration, approved.model] ++
    approved.baseline.pins ++ approved.water.pins ++ approved.carbon.pins ++
    [approved.receiver, approved.stock.candidate, approved.stock.output]

def Selected (approved : Approval) (sources : Originals) : Prop :=
  let expected := approved.pins
  sources.pins = expected ∧ expected.Nodup ∧
    (approved.transfer :: expected).all GeoLean.Wire.Graph.digestSyntax = true ∧
    approved.water.field.protocol = approved.protocol ∧ approved.carbon.field.protocol = approved.protocol

instance (approved : Approval) (sources : Originals) : Decidable (Selected approved sources) := by
  unfold Selected
  infer_instance

private def Approval.control (approved : Approval) : State → ControlApproval
  | .water => approved.water
  | .carbon => approved.carbon

private def Originals.control (sources : Originals) : State → ControlOriginals
  | .water => sources.water
  | .carbon => sources.carbon

inductive Failure where
  | identityMismatch
  | fieldRejected (axis : State) (reason : WaterCarbonFeedbackOriginals.Failure)
  | modelRejected (axis : State) (reason : WaterCarbonFeedbackModel.Failure)
  | configurationRejected (axis : State) (reason : WaterCarbonFeedbackStock.Failure)
  | controlMismatch (axis : State)
  | runsRejected (reason : WaterCarbonFeedbackRuns.Failure)
  | ledgerRejected (reason : WaterCarbonFeedbackLedger.Failure)
  | balanceContext
  | claimMismatch
  deriving DecidableEq

private def checkControl (limits : Limits) (approved : Approval) (sources : Originals) (axis : State) :
    Except Failure Trial := do
  let selected := approved.control axis
  let original := sources.control axis
  let field ← (WaterCarbonFeedbackOriginals.check selected.field original.selection original.measurement limits).mapError
    (Failure.fieldRejected axis)
  let modelPins : WaterCarbonFeedbackModel.Selection :=
    ⟨approved.transfer, approved.receiver, approved.configuration, approved.model,
      approved.baseline.request, selected.run.request, approved.baseline.trajectory, selected.run.trajectory⟩
  let modelSources : WaterCarbonFeedbackModel.Originals :=
    ⟨sources.protocol, sources.baseline.request, original.run.request,
      sources.baseline.trajectory, original.run.trajectory⟩
  let model ← (WaterCarbonFeedbackModel.check field modelPins modelSources).mapError (Failure.modelRejected axis)
  let stock ← (WaterCarbonFeedbackStock.check model sources.configuration).mapError (Failure.configurationRejected axis)
  unless stock.opening.controlled = axis do
    throw (Failure.controlMismatch axis)
  return ⟨selected.field, original.selection, original.measurement, limits,
    field, modelPins, modelSources, model, sources.configuration, stock⟩

structure Replayed (limits : Limits) (approved : Approval) (sources : Originals) where
  selected : Selected approved sources
  water : Trial
  carbon : Trial
  waterExact : checkControl limits approved sources .water = .ok water
  carbonExact : checkControl limits approved sources .carbon = .ok carbon
  registered : Registered water carbon sources.model
  ledger : WaterCarbonFeedbackLedger.Checked registered sources.stock approved.stock
  report : WaterCarbonFeedbackBalance.Review
  reportExact : WaterCarbonFeedbackBalance.review ledger = some report

def replay (limits : Limits) (approved : Approval) (sources : Originals) :
    Except Failure (Replayed limits approved sources) := do
  if selected : Selected approved sources then
    match waterExact : checkControl limits approved sources .water with
    | .error reason => throw reason
    | .ok water =>
      match carbonExact : checkControl limits approved sources .carbon with
      | .error reason => throw reason
      | .ok carbon =>
        let registered ← (WaterCarbonFeedbackRuns.check water carbon sources.model).mapError Failure.runsRejected
        let ledger ← (WaterCarbonFeedbackLedger.check registered sources.stock approved.stock).mapError Failure.ledgerRejected
        match reportExact : WaterCarbonFeedbackBalance.review ledger with
        | none => throw .balanceContext
        | some report =>
          return ⟨selected, water, carbon, waterExact, carbonExact, registered, ledger, report, reportExact⟩
  else throw .identityMismatch

structure Claim where
  report : WaterCarbonFeedbackBalance.Review
  decision : Decision

structure Verified (limits : Limits) (approved : Approval) (sources : Originals) (claim : Claim) where
  replayed : Replayed limits approved sources
  reportExact : replayed.report = claim.report
  decisionExact : replayed.report.decision = claim.decision

/-- Check every claimed dated row and both individual controls, plus the
claimed summary decision. An authentic rejected case is valid evidence. -/
def verify (limits : Limits) (approved : Approval) (sources : Originals) (claim : Claim) :
    Except Failure (Verified limits approved sources claim) := do
  let replayed ← replay limits approved sources
  if exactClaim : replayed.report = claim.report ∧ replayed.report.decision = claim.decision then
    return ⟨replayed, exactClaim.1, exactClaim.2⟩
  else throw .claimMismatch

theorem Verified.original_roles {limits approved sources claim}
    (verified : Verified limits approved sources claim) : sources.pins = approved.pins :=
  verified.replayed.selected.1

theorem Verified.stock_sound {limits approved sources claim}
    (verified : Verified limits approved sources claim)
    (stability : Checked verified.replayed.registered.model) {path : ℝ → RealPoint}
    (solution : verified.replayed.registered.Solution .baseline path) :
    claim.report.StockSound verified.replayed.registered path := by
  rw [← verified.reportExact]
  exact WaterCarbonFeedbackBalance.review_sound verified.replayed.ledger stability solution
    verified.replayed.reportExact

theorem Verified.rejects_adverse {limits approved sources claim} (verified : Verified limits approved sources claim)
    (adverse : .rejected ∈ claim.report.decisions) : claim.decision = .rejected := by
  rw [← verified.decisionExact, verified.reportExact]
  exact claim.report.rejects_any adverse

end GeoLean.Coupling.WaterCarbonFeedbackReplay

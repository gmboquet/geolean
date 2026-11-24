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

structure ControlContext where
  approval : Approved
  selection : Original
  measurement : Original
  modelPins : WaterCarbonFeedbackModel.Selection
  modelSources : WaterCarbonFeedbackModel.Originals
  configuration : Original

def controlContext (approved : Approval) (sources : Originals) (axis : State) : ControlContext :=
  let selected := approved.control axis
  let original := sources.control axis
  let modelPins : WaterCarbonFeedbackModel.Selection :=
    ⟨approved.transfer, approved.receiver, approved.configuration, approved.model,
      approved.baseline.request, selected.run.request, approved.baseline.trajectory, selected.run.trajectory⟩
  let modelSources : WaterCarbonFeedbackModel.Originals :=
    ⟨sources.protocol, sources.baseline.request, original.run.request,
      sources.baseline.trajectory, original.run.trajectory⟩
  ⟨selected.field, original.selection, original.measurement, modelPins, modelSources, sources.configuration⟩

def ControlContext.checkField (ctx : ControlContext) (limits : Limits) :=
  WaterCarbonFeedbackOriginals.check ctx.approval ctx.selection ctx.measurement limits

def ControlContext.trial (ctx : ControlContext) {limits : Limits}
    (field : WaterCarbonFeedbackOriginals.Checked ctx.approval ctx.selection ctx.measurement limits)
    (model : WaterCarbonFeedbackModel.Checked field ctx.modelPins ctx.modelSources)
    (stock : WaterCarbonFeedbackStock.Checked model ctx.configuration) : Trial :=
  ⟨ctx.approval, ctx.selection, ctx.measurement, limits, field,
    ctx.modelPins, ctx.modelSources, model, ctx.configuration, stock⟩

def checkControl (limits : Limits) (approved : Approval) (sources : Originals) (axis : State) :
    Except Failure Trial := do
  let ctx := controlContext approved sources axis
  let field ← (ctx.checkField limits).mapError (Failure.fieldRejected axis)
  let model ← (WaterCarbonFeedbackModel.check field ctx.modelPins ctx.modelSources).mapError
    (Failure.modelRejected axis)
  let stock ← (WaterCarbonFeedbackStock.check model ctx.configuration).mapError (Failure.configurationRejected axis)
  unless stock.opening.controlled = axis do
    throw (Failure.controlMismatch axis)
  return ctx.trial field model stock

/-- Separate the three original-input checks without permitting a caller to
substitute a result from a different request, configuration or control. -/
structure ControlAdmission (limits : Limits) (ctx : ControlContext) (axis : State) where
  field : WaterCarbonFeedbackOriginals.Checked ctx.approval ctx.selection ctx.measurement limits
  model : WaterCarbonFeedbackModel.Checked field ctx.modelPins ctx.modelSources
  stock : WaterCarbonFeedbackStock.Checked model ctx.configuration
  fieldExact : ctx.checkField limits = .ok field
  modelExact : WaterCarbonFeedbackModel.check field ctx.modelPins ctx.modelSources = .ok model
  stockExact : WaterCarbonFeedbackStock.check model ctx.configuration = .ok stock
  control : stock.opening.controlled = axis

/-- Retain the decoded original documents separately from their projected
runs and opening stock. Each successful stage contributes its exact equation
to the same control admission. -/
def ControlAdmission.fromField {limits : Limits} {ctx : ControlContext} (axis : State)
    {field : WaterCarbonFeedbackOriginals.Checked ctx.approval ctx.selection ctx.measurement limits}
    (fieldExact : ctx.checkField limits = .ok field) : Option (ControlAdmission limits ctx axis) := do
  if pins : WaterCarbonFeedbackModel.Selected ctx.approval ctx.modelPins ctx.modelSources then
    let ⟨documents, decoded⟩ ← (WaterCarbonFeedbackModel.decodeOriginals ctx.modelSources limits).attach
    let ⟨_, projected⟩ ← (WaterCarbonFeedbackModel.projectValues field.selectedValue ctx.modelPins documents).attach
    let model := WaterCarbonFeedbackModel.Checked.fromDocuments pins decoded projected
    let modelExact := WaterCarbonFeedbackModel.Checked.fromDocuments_exact pins decoded projected
    let ⟨configuration, configurationDecoded⟩ ←
      (GeoLean.Wire.Fields.decodeBytes some ctx.configuration.bytes limits).attach
    let ⟨opening, openingProjected⟩ ←
      (WaterCarbonFeedbackStock.decodeOpening field.selectedValue ctx.modelPins.receiver configuration).attach
    if valid : ctx.configuration.measuredDigest = ctx.modelPins.configuration ∧
        opening.initialCarbon = WaterCarbonFeedbackStock.carbonOpening opening.controlled model.operands ∧
        opening.controlled = axis then
      let stock := WaterCarbonFeedbackStock.Checked.fromValue (model := model)
        valid.1 configurationDecoded openingProjected valid.2.1
      let stockExact := WaterCarbonFeedbackStock.Checked.fromValue_exact (model := model)
        valid.1 configurationDecoded openingProjected valid.2.1
      return ⟨field, model, stock, fieldExact, modelExact, stockExact, valid.2.2⟩
    else none
  else none

def ControlAdmission.trial {limits ctx axis} (admitted : ControlAdmission limits ctx axis) : Trial :=
  ctx.trial admitted.field admitted.model admitted.stock

theorem ControlAdmission.exact {limits approved sources axis}
    (admitted : ControlAdmission limits (controlContext approved sources axis) axis) :
    checkControl limits approved sources axis = .ok admitted.trial := by
  simp [checkControl, ControlAdmission.trial, admitted.fieldExact, admitted.modelExact, admitted.stockExact, admitted.control,
    Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]

#print axioms ControlAdmission.exact

structure Replayed (limits : Limits) (approved : Approval) (sources : Originals) where
  selected : Selected approved sources
  water : Trial
  carbon : Trial
  waterExact : checkControl limits approved sources .water = .ok water
  carbonExact : checkControl limits approved sources .carbon = .ok carbon
  registered : Registered water carbon sources.model
  registeredExact : WaterCarbonFeedbackRuns.check water carbon sources.model = .ok registered
  ledger : WaterCarbonFeedbackLedger.Checked registered sources.stock approved.stock
  ledgerExact : WaterCarbonFeedbackLedger.check registered sources.stock approved.stock = .ok ledger
  report : WaterCarbonFeedbackBalance.Review
  reportExact : WaterCarbonFeedbackBalance.review ledger = some report

private def retainCheck {ε α : Type} (checked : Except ε α) :
    Except ε {value : α // checked = .ok value} :=
  match checked with
  | .error reason => .error reason
  | .ok value => .ok ⟨value, rfl⟩

private theorem retainCheck_exact {ε α : Type} {checked : Except ε α} {value : α}
    (exact : checked = .ok value) :
    retainCheck checked = .ok ⟨value, exact⟩ := by
  subst checked
  rfl

private def retainReport (checked : Option WaterCarbonFeedbackBalance.Review) :
    Except Failure {report : WaterCarbonFeedbackBalance.Review // checked = some report} :=
  match checked with
  | none => .error .balanceContext
  | some report => .ok ⟨report, rfl⟩

private theorem retainReport_exact {checked : Option WaterCarbonFeedbackBalance.Review}
    {report : WaterCarbonFeedbackBalance.Review} (exact : checked = some report) :
    retainReport checked = .ok ⟨report, exact⟩ := by
  subst checked
  rfl

def replay (limits : Limits) (approved : Approval) (sources : Originals) :
    Except Failure (Replayed limits approved sources) := do
  if selected : Selected approved sources then
    let ⟨water, waterExact⟩ ← retainCheck (checkControl limits approved sources .water)
    let ⟨carbon, carbonExact⟩ ← retainCheck (checkControl limits approved sources .carbon)
    let ⟨registered, registeredExact⟩ ←
      (retainCheck (WaterCarbonFeedbackRuns.check water carbon sources.model)).mapError Failure.runsRejected
    let ⟨ledger, ledgerExact⟩ ←
      (retainCheck (WaterCarbonFeedbackLedger.check registered sources.stock approved.stock)).mapError Failure.ledgerRejected
    let ⟨report, reportExact⟩ ← retainReport (WaterCarbonFeedbackBalance.review ledger)
    return ⟨selected, water, carbon, waterExact, carbonExact, registered, registeredExact,
      ledger, ledgerExact, report, reportExact⟩
  else throw .identityMismatch

/-- Compose the retained acceptance equations without reducing original byte
parsers again at the final decision boundary. -/
theorem Replayed.exact {limits approved sources} (witness : Replayed limits approved sources) :
    replay limits approved sources = .ok witness := by
  cases witness with
  | mk selected water carbon waterExact carbonExact registered registeredExact ledger ledgerExact
      report reportExact =>
      simp [replay, selected, retainCheck_exact waterExact, retainCheck_exact carbonExact,
        retainCheck_exact registeredExact, retainCheck_exact ledgerExact, retainReport_exact reportExact,
        Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]

structure Claim where
  report : WaterCarbonFeedbackBalance.Review
  decision : Decision

/-- Compare one projection after the original ledger and claim have been
admitted, including the claim's separately stated verdict. -/
def claimProjectionMatches {limits approved sources α} [DecidableEq α]
    (replayed : Option (Replayed limits approved sources)) (claim : Option Claim)
    (reported : WaterCarbonFeedbackBalance.Review → α) (claimed : Claim → α) : Bool :=
  match replayed, claim with
  | some replayed, some claim => decide (reported replayed.report = claimed claim)
  | _, _ => false

theorem claimProjectionMatches_exact {limits approved sources α} [DecidableEq α]
    (replayed : Option (Replayed limits approved sources)) (claim : Option Claim)
    (reported : WaterCarbonFeedbackBalance.Review → α) (claimed : Claim → α)
    {result : Replayed limits approved sources} {decoded : Claim}
    (replayedExact : replayed = some result) (claimExact : claim = some decoded)
    (matched : claimProjectionMatches replayed claim reported claimed = true) :
    reported result.report = claimed decoded := by
  simpa only [claimProjectionMatches, replayedExact, claimExact, decide_eq_true_eq] using matched

/-- Compare one report projection independently of the remaining fields. -/
def reportProjectionMatches {limits approved sources α} [DecidableEq α]
    (replayed : Option (Replayed limits approved sources)) (claim : Option Claim)
    (project : WaterCarbonFeedbackBalance.Review → α) : Bool :=
  claimProjectionMatches replayed claim project (fun decoded => project decoded.report)

theorem reportProjectionMatches_exact {limits approved sources α} [DecidableEq α]
    (replayed : Option (Replayed limits approved sources)) (claim : Option Claim)
    (project : WaterCarbonFeedbackBalance.Review → α)
    {result : Replayed limits approved sources} {decoded : Claim}
    (replayedExact : replayed = some result) (claimExact : claim = some decoded)
    (matched : reportProjectionMatches replayed claim project = true) :
    project result.report = project decoded.report :=
  claimProjectionMatches_exact replayed claim project (fun item => project item.report)
    replayedExact claimExact matched

#print axioms reportProjectionMatches_exact

structure Verified (limits : Limits) (approved : Approval) (sources : Originals) (claim : Claim) where
  replayed : Replayed limits approved sources
  reportExact : replayed.report = claim.report
  decisionExact : replayed.report.decision = claim.decision

private theorem sameReport {left right : WaterCarbonFeedbackBalance.Review}
    (terminal : left.horizon = right.horizon) (dated : left.dated = right.dated)
    (water : left.waterControl = right.waterControl) (carbon : left.carbonControl = right.carbonControl) :
    left = right := by
  cases left
  cases right
  simp only [WaterCarbonFeedbackBalance.Review.mk.injEq]
  exact ⟨terminal, dated, water, carbon⟩

def Verified.fromProjections {limits approved sources claim}
    (replayed : Replayed limits approved sources)
    (terminal : replayed.report.horizon = claim.report.horizon)
    (dated : replayed.report.dated = claim.report.dated)
    (water : replayed.report.waterControl = claim.report.waterControl)
    (carbon : replayed.report.carbonControl = claim.report.carbonControl)
    (summary : replayed.report.decision = claim.decision) : Verified limits approved sources claim :=
  ⟨replayed, sameReport terminal dated water carbon, summary⟩

/-- Check every claimed dated row and both individual controls, plus the
claimed summary decision. An authentic rejected case is valid evidence. -/
def verify (limits : Limits) (approved : Approval) (sources : Originals) (claim : Claim) :
    Except Failure (Verified limits approved sources claim) := do
  let replayed ← replay limits approved sources
  if exactClaim : replayed.report = claim.report ∧ replayed.report.decision = claim.decision then
    return ⟨replayed, exactClaim.1, exactClaim.2⟩
  else throw .claimMismatch

theorem Verified.exact {limits approved sources claim}
    (verified : Verified limits approved sources claim) :
    verify limits approved sources claim = .ok verified := by
  cases verified with
  | mk replayed reportExact decisionExact =>
      have exactClaim := And.intro reportExact decisionExact
      simp only [verify, replayed.exact, Bind.bind, Except.bind, dif_pos exactClaim, Pure.pure, Except.pure]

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

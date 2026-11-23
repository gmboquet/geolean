import GeoLean.Statistics.SharedStudyCoverage
import GeoLean.Dynamics.E2ECoupledForwardTerminals

/-! Bind the original witnessed procedure to the prospective coupled-affine
terminal projection before replaying any confirmation outcomes. -/
namespace GeoLean.Statistics.CoupledForwardCoverage

open GeoLean.Wire GeoLean.Wire.Fields GeoLean.Dynamics
open GeoLean.Dynamics.E2ECoupledForwardTerminals (Projection OriginalProjection)
open GeoLean.Dynamics.RegisteredFEMPublication (Replay)
open GeoLean.Dynamics.ForcedSharedAgeSupport.InversePublication (PosteriorProjection)
open GeoLean.FEM.MixedSquareReplay (Claim)
open SharedHistoryCoverage SharedStudyCoverage MeasureTheory

private def member? (value : Value) (key : String) : Option Value := do
  let .object fields := value | none
  field? fields key

private def identity? (value : Value) : Option String := do
  let identity ← member? value "identity"
  literal? "scicert-canonical-json-sha256-domain" (← member? identity "algorithm")
  let .string digest ← member? identity "digest" | none
  return digest

abbrev reference {bits protocol alignment alignmentPin registrationPin base claim}
    (projection : Projection bits protocol alignment alignmentPin registrationPin base claim)
    (model : GeoLean.E2EDiffusionMean.Model) : E2EForwardPublication.Projection :=
  E2ECoupledForwardTerminals.reference projection model

def RegisteredSource (anchors : Anchors) (protocol : Value) (alignmentPin registrationPin : String) (base : Replay) : Prop :=
  identity? protocol = some anchors.protocol ∧ anchors.alignment = alignmentPin ∧ anchors.registration = registrationPin ∧
  anchors.reservoirModel = base.registration.affineSourceSha256 ∧ anchors.slowForcing = base.registration.slowForcing ∧
  anchors.scale = 1 ∧ anchors.effectiveGain = base.registration.gain

instance (anchors : Anchors) (protocol : Value) (alignmentPin registrationPin : String) (base : Replay) :
    Decidable (RegisteredSource anchors protocol alignmentPin registrationPin base) := by
  unfold RegisteredSource
  infer_instance

def checkDesign (anchors : Anchors) (fitted : FittedDesign) (forward : E2EForwardPublication.Projection)
    (posterior : PosteriorProjection) (procedure identification : Value) : Option Unit := do
  guard (Matches fitted forward posterior)
  expectedFit anchors fitted posterior identification
  let (law, sampler) ← samplerSource anchors fitted procedure
  guard (anchors.scale = 1)
  expectedForcing anchors forward sampler E2EForwardPublication.ForcingLaw.coupled.tag
  expectedTransport anchors fitted law

theorem checkDesign_matches {anchors fitted forward posterior procedure identification}
    (accepted : checkDesign anchors fitted forward posterior procedure identification = some ()) :
    Matches fitted forward posterior := by
  unfold checkDesign at accepted
  obtain ⟨_, checked, _⟩ := Option.bind_eq_some_iff.mp accepted
  simpa [guard] using checked

/-- Retain the decoded statistical procedure and the physical reference
that it must use. The selected posterior is supplied by the inverse proof. -/
structure Ready {limits bits execution alignment alignmentPin registrationPin base claim}
    (original : OriginalProjection limits bits execution alignment alignmentPin registrationPin base claim)
    (anchors : Anchors) (posterior : PosteriorProjection) (procedureBytes identificationBytes : List UInt8) where
  source : RegisteredSource anchors original.protocol alignmentPin registrationPin base
  model : GeoLean.E2EDiffusionMean.Model
  modelRead : GeoLean.E2EDiffusionMean.decodeProtocolModel original.protocol = some model
  procedure : Value
  identification : Value
  procedureRead : decodeBytes some procedureBytes limits = some procedure
  identificationRead : decodeBytes some identificationBytes limits = some identification
  fitted : FittedDesign
  fittedRead : decodeFittedDesign procedure = some fitted
  design : checkDesign anchors fitted (reference original.projection model) posterior procedure identification = some ()
  valid : fitted.design.Valid
  roster : List (List String)
  frozen : frozenConfirmationRoster fitted.design fitted.first fitted.second original.protocol procedure = some roster

def preflight {limits bits execution alignment alignmentPin registrationPin base claim}
    (original : OriginalProjection limits bits execution alignment alignmentPin registrationPin base claim)
    (anchors : Anchors) (posterior : PosteriorProjection) (procedureBytes identificationBytes : List UInt8) :
    Option (Ready original anchors posterior procedureBytes identificationBytes) := do
  let .isTrue source := inferInstanceAs (Decidable (RegisteredSource anchors original.protocol alignmentPin registrationPin base)) | none
  let ⟨model, hModel⟩ ← (GeoLean.E2EDiffusionMean.decodeProtocolModel original.protocol).attach
  let ⟨procedure, hProcedure⟩ ← (decodeBytes some procedureBytes limits).attach
  let ⟨identification, hIdentification⟩ ← (decodeBytes some identificationBytes limits).attach
  let ⟨fitted, hFitted⟩ ← (decodeFittedDesign procedure).attach
  let .isTrue design := inferInstanceAs (Decidable
    (checkDesign anchors fitted (reference original.projection model) posterior procedure identification = some ())) | none
  let .isTrue valid := inferInstanceAs (Decidable fitted.design.Valid) | none
  let ⟨roster, frozen⟩ ← (frozenConfirmationRoster fitted.design fitted.first fitted.second original.protocol procedure).attach
  return ⟨source, model, hModel, procedure, identification, hProcedure, hIdentification, fitted, hFitted, design,
    valid, roster, frozen⟩

theorem Ready.exact_mean {limits bits execution alignment alignmentPin registrationPin base claim}
    {original : OriginalProjection limits bits execution alignment alignmentPin registrationPin base claim}
    {anchors posterior procedureBytes identificationBytes}
    (ready : Ready original anchors posterior procedureBytes identificationBytes) :
    GeoLean.E2EDiffusionMean.ExactMean ready.model (reference original.projection ready.model).mean :=
  GeoLean.E2EDiffusionMean.exact_mean_sound rfl

inductive Refusal where
  | preflight
  | statistics (reason : StatisticsRefusal)

structure Checked {limits bits alignment alignmentPin registrationPin base claim}
    (raw : StatisticalOriginals) (witness : GeoLean.RecordedRun.ConfirmationWords.Pins)
    (original : OriginalProjection limits bits raw.execution alignment alignmentPin registrationPin base claim)
    (anchors : Anchors) (posterior : PosteriorProjection) (identificationBytes : List UInt8) where
  ready : Ready original anchors posterior raw.procedure identificationBytes
  result : StatisticalReplay
  evidence : StatisticalEvidence witness raw limits result

/-- Finish the statistical check using the same execution and procedure that
passed preflight. The original byte identities are indices of the proof. -/
def replayReady {limits bits alignment alignmentPin registrationPin base claim raw witness}
    {original : OriginalProjection limits bits raw.execution alignment alignmentPin registrationPin base claim}
    {anchors posterior identificationBytes}
    (ready : Ready original anchors posterior raw.procedure identificationBytes) :
    Except Refusal (Checked raw witness original anchors posterior identificationBytes) := do
  match statistical : replayWitnessedStatistics witness raw limits with
  | .error reason => throw (.statistics reason)
  | .ok result => return ⟨ready, result, replayWitnessedStatistics_sound statistical⟩

def replay {limits bits alignment alignmentPin registrationPin base claim}
    (raw : StatisticalOriginals) (witness : GeoLean.RecordedRun.ConfirmationWords.Pins)
    (original : OriginalProjection limits bits raw.execution alignment alignmentPin registrationPin base claim)
    (anchors : Anchors) (posterior : PosteriorProjection) (identificationBytes : List UInt8) :
    Except Refusal (Checked raw witness original anchors posterior identificationBytes) := do
  let some ready := preflight original anchors posterior raw.procedure identificationBytes | throw .preflight
  replayReady ready

theorem replayReady_same_preflight {limits bits alignment alignmentPin registrationPin base claim raw witness}
    {original : OriginalProjection limits bits raw.execution alignment alignmentPin registrationPin base claim}
    {anchors posterior identificationBytes}
    {ready : Ready original anchors posterior raw.procedure identificationBytes}
    {checked : Checked raw witness original anchors posterior identificationBytes}
    (accepted : replayReady ready = .ok checked) : checked.ready = ready := by
  unfold replayReady at accepted
  split at accepted
  · contradiction
  · cases accepted
    rfl

theorem Checked.matches {limits bits alignment alignmentPin registrationPin base claim raw witness}
    {original : OriginalProjection limits bits raw.execution alignment alignmentPin registrationPin base claim}
    {anchors posterior identificationBytes} (checked : Checked raw witness original anchors posterior identificationBytes) :
    Matches checked.result.fitted (reference original.projection checked.ready.model) posterior := by
  obtain ⟨_, procedure, _, _, originalRead, fittedRead, _⟩ := checked.evidence.sources
  have sameProcedure : procedure = checked.ready.procedure :=
    Option.some.inj (originalRead.symm.trans checked.ready.procedureRead)
  rw [sameProcedure] at fittedRead
  have sameDesign : checked.ready.fitted = checked.result.fitted :=
    Option.some.inj (checked.ready.fittedRead.symm.trans fittedRead)
  exact sameDesign ▸ checkDesign_matches checked.ready.design

theorem Checked.coverage {limits bits alignment alignmentPin registrationPin base claim raw witness}
    {original : OriginalProjection limits bits raw.execution alignment alignmentPin registrationPin base claim}
    {anchors posterior identificationBytes} (checked : Checked raw witness original anchors posterior identificationBytes)
    (weight slowFirst fastFirst slowSecond fastSecond : ℝ)
    (weightRef : ∀ table, posterior.historyProbabilities = some table →
      ∀ band, table.lookup checked.result.fitted.first = some band →
        (band.1 : ℝ) ≤ weight ∧ weight ≤ (band.2 : ℝ))
    (firstRef : ∀ slow fast, (checked.result.fitted.first, slow, fast) ∈ (reference original.projection checked.ready.model).terminals →
      (⟨slow.1, slow.2⟩ : Band).Contains slowFirst ∧ (⟨fast.1, fast.2⟩ : Band).Contains fastFirst)
    (secondRef : ∀ slow fast, (checked.result.fitted.second, slow, fast) ∈ (reference original.projection checked.ready.model).terminals →
      (⟨slow.1, slow.2⟩ : Band).Contains slowSecond ∧ (⟨fast.1, fast.2⟩ : Band).Contains fastSecond)
    (retain : Words checked.result.fitted.design → Fin checked.result.fitted.design.params.count → Bool) :
    let d := checked.result.fitted.design
    let mean := ((reference original.projection checked.ready.model).mean : ℝ)
    (checked.result.published.coverage : ℝ) ≤ (law d.params.count).real {words | ∀ j,
      (report d (tally d words (retain words)) j).interval.Contains (mix weight
        (physicalValues mean slowFirst fastFirst 1 j) (physicalValues mean slowSecond fastSecond 0 j))} :=
  coverage_of_matches checked.evidence checked.matches weight slowFirst fastFirst slowSecond fastSecond
    weightRef firstRef secondRef retain

#print axioms checkDesign_matches
#print axioms Ready.exact_mean
#print axioms replayReady_same_preflight
#print axioms Checked.matches
#print axioms Checked.coverage

end GeoLean.Statistics.CoupledForwardCoverage

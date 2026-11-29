import GeoLean.Scientific.VariationalTargetSource
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Original model, target and QoI declarations for world realizations whose
observation may be nonlinear, including the squared L² integral. -/
namespace GeoLean.General.ScientificTypeSource

open MeasureTheory

inductive VariationalObservableKind where
  | stateIntegral
  | stateL2Squared

def VariationalObservableKind.wireName : VariationalObservableKind → String
  | .stateIntegral => "state-integral/v1"
  | .stateL2Squared => "state-l2-squared/v1"

structure VariationalObservation (V X : Type*) [MeasurableSpace X] where
  kind : VariationalObservableKind
  measure : Measure X
  field : V → X → ℝ

def VariationalObservation.integrand {V X : Type*} [MeasurableSpace X]
    (observation : VariationalObservation V X) (state : V) (point : X) : ℝ :=
  match observation.kind with
  | .stateIntegral => observation.field state point
  | .stateL2Squared => observation.field state point ^ 2

noncomputable def VariationalObservation.value {V X : Type*} [MeasurableSpace X]
    (observation : VariationalObservation V X) (state : V) : ℝ :=
  ∫ point, observation.integrand state point ∂observation.measure

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace X]

structure VariationalObservationWitness (model : VariationalModel V) (observation : VariationalObservation V X) where
  existence : String
  uniqueness : Option String
  mode : TargetMode
  valid : mode.Valid (observation.value '' model.solutionSet)

/-- The original requests and decoded declarations determine the named model,
target, observation kind and unit. The mathematical interpretation of the
selected field and measure remains an independent premise. -/
structure OriginalVariationalObservation
    {modelBytes modelRequestBytes modelLimits modelDigest modelDeclaration modelRequest}
    {targetBytes targetRequestBytes targetLimits targetDigest targetDeclaration targetRequest}
    {qoiBytes qoiRequestBytes qoiLimits qoiDigest qoiDeclaration qoiRequest}
    (_originalModel : OriginalModelCertificate modelBytes modelRequestBytes modelLimits
      modelDigest modelDeclaration modelRequest)
    (_originalTarget : OriginalTargetCertificate targetBytes targetRequestBytes targetLimits
      targetDigest targetDeclaration targetRequest)
    (_originalQoi : OriginalQoiCertificate qoiBytes qoiRequestBytes qoiLimits qoiDigest qoiDeclaration qoiRequest)
    (modelSource targetSource qoiSource : SourceIndex) (modelRoot targetRoot qoiRoot : String)
    {model : VariationalModel V} {observation : VariationalObservation V X} (unit : GeoLean.Dimension)
    (witness : VariationalObservationWitness model observation)
    (interpreted : SourceIndex → SourceIndex → VariationalModel V → VariationalObservation V X → Prop) : Prop where
  model_exact : model.source = modelSource ∧ modelSource.digest = modelDigest ∧ modelSource.bytes = modelBytes.length
  target_exact : targetSource.digest = targetDigest ∧ targetSource.bytes = targetBytes.length
  qoi_exact : qoiSource.digest = qoiDigest ∧ qoiSource.bytes = qoiBytes.length
  requests_exact : modelRequest.rootKind = "scientific-declaration" ∧ modelRequest.target = modelRoot ∧
    modelRequest.authority = "mathematical" ∧
    targetRequest.rootKind = "scientific-declaration" ∧ targetRequest.target = targetRoot ∧
    targetRequest.authority = "mathematical" ∧
    qoiRequest.rootKind = "scientific-declaration" ∧ qoiRequest.target = qoiRoot ∧
    qoiRequest.authority = "mathematical"
  links_exact : targetDeclaration.model = modelDeclaration.identifier ∧
    qoiDeclaration.model = modelDeclaration.identifier ∧ qoiDeclaration.target = targetDeclaration.identifier
  observable_exact : qoiDeclaration.functional = observation.kind.wireName
  unit_exact : targetDeclaration.outputUnit = GeoLean.Scientific.Dimensions.integerWire unit
  mode_exact : targetDeclaration.mode = targetModeName witness.mode
  witnesses_exact : targetDeclaration.existence = witness.existence ∧ targetDeclaration.uniqueness = witness.uniqueness
  original_interpretation : interpreted modelSource qoiSource model observation
  integrable : ∀ state ∈ model.solutionSet, Integrable (observation.integrand state) observation.measure

/-- SciCert's scientific-declaration request checks syntax with mathematical
authority. The original world separately declares the authority of its
realization, whose assumptions and nonemptiness require independent evidence. -/
structure OriginalWorldCertificate.RealizesSelectedObservation
    {bytes requestBytes limits sourceDigest declaration request}
    (_original : OriginalWorldCertificate bytes requestBytes limits sourceDigest declaration request)
    (source : SourceIndex) (requestedTarget : String) (assumptionMeaning : String → Prop)
    {model : VariationalModel V} {world : World}
    (realization : VariationalRealization model world)
    (independentlyChecked : SourceIndex → String → VariationalRealization model world → Prop) : Prop where
  source_exact : source.digest = sourceDigest ∧ source.bytes = bytes.length
  request_exact : request.rootKind = "scientific-declaration" ∧ request.target = requestedTarget ∧
    request.authority = "mathematical"
  assumptions_exact : world.assumptions = declaration.assumptions.map assumptionMeaning
  authority_exact : declaration.authority = authorityName world.authority
  witness_checked : independentlyChecked source declaration.nonemptyWitness realization

/-- Two distinct values reached by a checked original world belong to the full
output image and force the original target declaration to be set valued. -/
theorem OriginalWorldCertificate.RealizesSelectedObservation.distinctObservedValues_force_setValued
    {worldBytes worldRequestBytes worldLimits worldDigest worldDeclaration worldRequest worldSource worldRoot
      assumptionMeaning}
    {originalWorld : OriginalWorldCertificate worldBytes worldRequestBytes worldLimits
      worldDigest worldDeclaration worldRequest}
    {model : VariationalModel V} {world : World} {realization : VariationalRealization model world}
    {independentlyChecked : SourceIndex → String → VariationalRealization model world → Prop}
    (checkedWorld : originalWorld.RealizesSelectedObservation worldSource worldRoot assumptionMeaning
      realization independentlyChecked)
    {modelBytes modelRequestBytes modelLimits modelDigest modelDeclaration modelRequest
      targetBytes targetRequestBytes targetLimits targetDigest targetDeclaration targetRequest
      qoiBytes qoiRequestBytes qoiLimits qoiDigest qoiDeclaration qoiRequest}
    {originalModel : OriginalModelCertificate modelBytes modelRequestBytes modelLimits
      modelDigest modelDeclaration modelRequest}
    {originalTarget : OriginalTargetCertificate targetBytes targetRequestBytes targetLimits
      targetDigest targetDeclaration targetRequest}
    {originalQoi : OriginalQoiCertificate qoiBytes qoiRequestBytes qoiLimits qoiDigest qoiDeclaration qoiRequest}
    {modelSource targetSource qoiSource modelRoot targetRoot qoiRoot unit}
    {observation : VariationalObservation V X} {witness : VariationalObservationWitness model observation}
    {interpreted : SourceIndex → SourceIndex → VariationalModel V → VariationalObservation V X → Prop}
    (checked : OriginalVariationalObservation originalModel originalTarget originalQoi
      modelSource targetSource qoiSource modelRoot targetRoot qoiRoot unit witness interpreted)
    (first second : world.Carrier)
    (distinct : observation.value (realization.state first) ≠ observation.value (realization.state second)) :
    targetDeclaration.mode = "set-valued" ∧ world.assumptions ≠ [] ∧
      independentlyChecked worldSource worldDeclaration.nonemptyWitness realization ∧
      interpreted modelSource qoiSource model observation ∧
      observation.value (realization.state first) ∈ observation.value '' model.solutionSet ∧
      observation.value (realization.state second) ∈ observation.value '' model.solutionSet ∧
      Integrable (observation.integrand (realization.state first)) observation.measure ∧
      Integrable (observation.integrand (realization.state second)) observation.measure := by
  have member (w : world.Carrier) :
      observation.value (realization.state w) ∈ observation.value '' model.solutionSet :=
    ⟨realization.state w, realization.solves w, rfl⟩
  have setValued : witness.mode = .setValued := by
    cases mode : witness.mode with
    | unique =>
      have valid := witness.valid
      rw [mode, TargetMode.Valid] at valid
      obtain ⟨_, _, unique⟩ := valid
      exact False.elim (distinct ((unique _ (member first)).trans (unique _ (member second)).symm))
    | setValued => rfl
  have assumptionsNonempty : world.assumptions ≠ [] := by
    rw [checkedWorld.assumptions_exact]
    intro empty
    exact worldDeclaration.assumptions_nonempty (List.map_eq_nil_iff.mp empty)
  exact ⟨checked.mode_exact.trans (congrArg targetModeName setValued), assumptionsNonempty,
    checkedWorld.witness_checked, checked.original_interpretation, member first, member second,
    checked.integrable _ (realization.solves first), checked.integrable _ (realization.solves second)⟩

#print axioms OriginalWorldCertificate.RealizesSelectedObservation.distinctObservedValues_force_setValued

end GeoLean.General.ScientificTypeSource

import GeoLean.Scientific.VariationalTargetSource

/-! Original model transport declarations and the exact image of a checked target. -/
namespace GeoLean.General.ScientificTypeSource

inductive ModelTransportRole where
  | frame | domain | law | boundary
  deriving DecidableEq

def ModelTransportRole.field : ModelTransportRole → String
  | .frame => "frame"
  | .domain => "domain"
  | .law => "law"
  | .boundary => "boundary"

def ModelTransportRole.reference (model : Model) : ModelTransportRole → SourceIndex
  | .frame => model.space.frame.source
  | .domain => model.space.domain.source
  | .law => model.law.source
  | .boundary => model.boundary.source

private def ModelTransportRole.all : List ModelTransportRole := [.frame, .domain, .law, .boundary]

private theorem ModelTransportRole.mem_all (role : ModelTransportRole) : role ∈ all := by
  cases role <;> simp [all]

/-- Resolve each witness using its declared role and exact source and destination references. -/
abbrev ModelTransportApproval := ModelTransportRole → String → SourceIndex → SourceIndex → Bool

def TransportDeclaration.approved (declaration : TransportDeclaration)
    (origin destination : Model) (approve : ModelTransportApproval) (role : ModelTransportRole) : Bool :=
  (declaration.witness.lookup role.field).any
    (fun name => approve role name (role.reference origin) (role.reference destination))

def TransportDeclaration.ModelMatches (declaration : TransportDeclaration)
    (sourceDigest : String) (byteCount : Nat) (request : ChartRequest)
    (source : SourceIndex) (requestedTarget : String) (resolveModel : String → Option SourceIndex)
    (origin destination : Model) (approve : ModelTransportApproval) : Prop :=
  source.digest = sourceDigest ∧ source.bytes = byteCount ∧
    request.rootKind = "scientific-declaration" ∧ request.target = requestedTarget ∧
    resolveModel declaration.source = some origin.source ∧
    resolveModel declaration.destination = some destination.source ∧
    declaration.witness.lookup "dimension" = some "equal" ∧
    ModelTransportRole.all.all (declaration.approved origin destination approve) = true

private instance (declaration : TransportDeclaration) (sourceDigest : String) (byteCount : Nat)
    (request : ChartRequest) (source : SourceIndex) (requestedTarget : String)
    (resolveModel : String → Option SourceIndex) (origin destination : Model) (approve : ModelTransportApproval) :
    Decidable (declaration.ModelMatches sourceDigest byteCount request source requestedTarget
      resolveModel origin destination approve) := by
  unfold TransportDeclaration.ModelMatches
  infer_instance

/-- The typed model maps supply exact dimensions and original references.
Approval of the named role witnesses is supplied independently by the verifier. -/
structure OriginalTransportCertificate.CheckedModels
    {bytes requestBytes limits sourceDigest declaration request}
    (_original : OriginalTransportCertificate bytes requestBytes limits sourceDigest declaration request)
    (source : SourceIndex) (requestedTarget : String) (resolveModel : String → Option SourceIndex)
    (origin destination : Model) (approve : ModelTransportApproval) where
  matching : declaration.ModelMatches sourceDigest bytes.length request source requestedTarget
      resolveModel origin destination approve
  references : Transport origin destination

def OriginalTransportCertificate.checkModels {bytes requestBytes limits sourceDigest declaration request}
    (original : OriginalTransportCertificate bytes requestBytes limits sourceDigest declaration request)
    (source : SourceIndex) (requestedTarget : String) (resolveModel : String → Option SourceIndex)
    {origin destination : Model} (references : Transport origin destination) (approve : ModelTransportApproval) :
    Option (original.CheckedModels source requestedTarget resolveModel origin destination approve) :=
  if exact : declaration.ModelMatches sourceDigest bytes.length request source requestedTarget
      resolveModel origin destination approve then some ⟨exact, references⟩
  else none

theorem OriginalTransportCertificate.checkModels_accepts
    {bytes requestBytes limits sourceDigest declaration request source requestedTarget resolveModel}
    (original : OriginalTransportCertificate bytes requestBytes limits sourceDigest declaration request)
    {origin destination : Model} (references : Transport origin destination) (approve : ModelTransportApproval) :
    (original.checkModels source requestedTarget resolveModel references approve).isSome = true ↔
      declaration.ModelMatches sourceDigest bytes.length request source requestedTarget
        resolveModel origin destination approve := by
  unfold OriginalTransportCertificate.checkModels
  split <;> simp_all

theorem OriginalTransportCertificate.CheckedModels.witness_exact
    {bytes requestBytes limits sourceDigest declaration request source requestedTarget resolveModel origin destination approve}
    {original : OriginalTransportCertificate bytes requestBytes limits sourceDigest declaration request}
    (checked : original.CheckedModels source requestedTarget resolveModel origin destination approve)
    (role : ModelTransportRole) :
    ∃ witness, declaration.witness.lookup role.field = some witness ∧
      approve role witness (role.reference origin) (role.reference destination) = true := by
  obtain ⟨_, _, _, _, _, _, _, every⟩ := checked.matching
  have selected := (List.all_eq_true.mp every) role role.mem_all
  unfold TransportDeclaration.approved at selected
  cases lookup : declaration.witness.lookup role.field with
  | none => simp [lookup] at selected
  | some name => exact ⟨name, rfl, by simpa [lookup] using selected⟩

section TargetImage

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Combine the checked original references with actual state and output transport.
The independently selected interpretation binds each approved witness to the actual state map. -/
theorem OriginalTransportCertificate.CheckedModels.transportTarget_exact
    {bytes requestBytes limits sourceDigest declaration request source requestedTarget resolveModel origin destination approve}
    {original : OriginalTransportCertificate bytes requestBytes limits sourceDigest declaration request}
    (checked : original.CheckedModels source requestedTarget resolveModel origin destination approve)
    {originModel : VariationalModel V} {destinationModel : VariationalModel W}
    (origin_exact : originModel.source = origin.source)
    (destination_exact : destinationModel.source = destination.source)
    (target : ResolvedVariationalTarget originModel)
    (transport : GeoLean.Scientific.VariationalTransport.Transport originModel.problem destinationModel.problem)
    {mapApproved : SourceIndex → ModelTransportRole → String → SourceIndex → SourceIndex →
      (V ≃L[ℝ] W) → Prop}
    (checkedMap : ∀ role witness, declaration.witness.lookup role.field = some witness →
      approve role witness (role.reference origin) (role.reference destination) = true →
      mapApproved source role witness (role.reference origin) (role.reference destination) transport.map)
    (destinationTarget : SourceIndex) (output : W →L[ℝ] ℝ) (convert : ℝ → ℝ)
    (outputMap : ∀ state ∈ originModel.solutionSet, output (transport.map state) = convert (target.output state))
    (injective : Set.InjOn convert target.values) :
    let result := target.transportOutput transport destinationTarget output convert outputMap injective
    resolveModel declaration.source = some originModel.source ∧
      resolveModel declaration.destination = some destinationModel.source ∧
      origin.space.unit = destination.space.unit ∧
      (∀ role, ∃ witness, declaration.witness.lookup role.field = some witness ∧
        mapApproved source role witness (role.reference origin) (role.reference destination) transport.map) ∧
      result.source = destinationTarget ∧ result.mode = target.mode ∧
      result.values = convert '' target.values := by
  obtain ⟨_, _, _, _, originalModel, selectedModel, _, _⟩ := checked.matching
  refine ⟨?_, ?_, checked.references.dimension_equal, ?_, ?_⟩
  · rw [origin_exact]
    exact originalModel
  · rw [destination_exact]
    exact selectedModel
  · intro role
    obtain ⟨witness, lookup, approval⟩ := checked.witness_exact role
    exact ⟨witness, lookup, checkedMap role witness lookup approval⟩
  · exact target.transportOutput_exact transport destinationTarget output convert outputMap injective

/-- The independently resolved destination retains the declared mode and the
exact converted output image under the approved original transport. -/
theorem OriginalTransportCertificate.CheckedModels.transportToOriginalTarget_exact
    {bytes requestBytes limits sourceDigest declaration request source requestedTarget resolveModel origin destination approve}
    {original : OriginalTransportCertificate bytes requestBytes limits sourceDigest declaration request}
    (checked : original.CheckedModels source requestedTarget resolveModel origin destination approve)
    {originModel : VariationalModel V} {destinationModel : VariationalModel W}
    (origin_exact : originModel.source = origin.source)
    (destination_exact : destinationModel.source = destination.source)
    (target : ResolvedVariationalTarget originModel)
    (transport : GeoLean.Scientific.VariationalTransport.Transport originModel.problem destinationModel.problem)
    {mapApproved : SourceIndex → ModelTransportRole → String → SourceIndex → SourceIndex →
      (V ≃L[ℝ] W) → Prop}
    (checkedMap : ∀ role witness, declaration.witness.lookup role.field = some witness →
      approve role witness (role.reference origin) (role.reference destination) = true →
      mapApproved source role witness (role.reference origin) (role.reference destination) transport.map)
    {targetBytes targetRequestBytes targetLimits targetDigest targetDeclaration targetRequest
      targetSource requestedOutput resolveTargetModel unit output}
    (originalTarget : OriginalTargetCertificate targetBytes targetRequestBytes targetLimits targetDigest
      targetDeclaration targetRequest)
    {witness : VariationalTargetWitness destinationModel output}
    {result : ResolvedVariationalTarget destinationModel}
    (accepted : originalTarget.resolveVariational targetSource requestedOutput resolveTargetModel unit witness =
      some result)
    (modeApproved : targetDeclaration.mode = targetModeName target.mode)
    (convert : ℝ → ℝ)
    (outputMap : ∀ state ∈ originModel.solutionSet, output (transport.map state) = convert (target.output state))
    (injective : Set.InjOn convert target.values) :
    origin.space.unit = destination.space.unit ∧
      (∀ role, ∃ name, declaration.witness.lookup role.field = some name ∧
        mapApproved source role name (role.reference origin) (role.reference destination) transport.map) ∧
      result.source = targetSource ∧ result.mode = target.mode ∧ result.values = convert '' target.values := by
  obtain ⟨matching, exactSource, exactMode, _, exactImage⟩ := originalTarget.resolveVariational_exact accepted
  obtain ⟨_, _, _, _, _, _, declaredMode, _, _⟩ := matching
  have compatibleMode : witness.mode = target.mode := by
    have names := declaredMode.symm.trans modeApproved
    cases witnessMode : witness.mode <;> cases originMode : target.mode <;>
      simp_all [targetModeName]
  obtain ⟨_, _, dimensions, maps, _, _, image⟩ := checked.transportTarget_exact origin_exact destination_exact
    target transport checkedMap targetSource output convert outputMap injective
  exact ⟨dimensions, maps, exactSource, exactMode.trans compatibleMode, exactImage.trans image⟩

end TargetImage

#print axioms OriginalTransportCertificate.checkModels_accepts
#print axioms OriginalTransportCertificate.CheckedModels.witness_exact
#print axioms OriginalTransportCertificate.CheckedModels.transportTarget_exact
#print axioms OriginalTransportCertificate.CheckedModels.transportToOriginalTarget_exact

end GeoLean.General.ScientificTypeSource

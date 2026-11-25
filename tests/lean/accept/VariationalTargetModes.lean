import GeoLean.Scientific.VariationalTransportSource

namespace GeoLean.VariationalTargetFixture
open GeoLean.General GeoLean.General.ScientificTypeSource GeoLean.FEM.Variational

private def modelSource : SourceIndex := ⟨"zero-form-zero-load", 0⟩
private def targetSource : SourceIndex := ⟨"identity-qoi", 0⟩

private noncomputable def zeroModel : VariationalModel ℝ :=
  ⟨modelSource, ⟨0, 0⟩⟩

private theorem realized (value : ℝ) :
    value ∈ zeroModel.outputTarget (ContinuousLinearMap.id ℝ ℝ) := by
  refine ⟨value, ?_, rfl⟩
  intro test
  simp [zeroModel]

private noncomputable def zeroTarget : ResolvedVariationalTarget zeroModel :=
  ⟨targetSource, ContinuousLinearMap.id ℝ ℝ, .setValued, ⟨0, realized 0⟩⟩

theorem zero_model_target_is_set_valued :
    zeroTarget.mode = .setValued ∧ 0 ∈ zeroTarget.values ∧ 1 ∈ zeroTarget.values :=
  ⟨zeroTarget.nonunique_requires_setValued (realized 0) (realized 1) zero_ne_one, realized 0, realized 1⟩

private noncomputable def inconsistentModel : VariationalModel ℝ :=
  ⟨⟨"zero-form-identity-load", 0⟩, ⟨0, ContinuousLinearMap.id ℝ ℝ⟩⟩

private theorem inconsistent_model_no_solution : ¬ inconsistentModel.solutionSet.Nonempty := by
  rintro ⟨state, solving⟩
  have impossible := (GeoLean.Scientific.VariationalTransport.mem_solutionSet _ state).mp solving 1
  simp [inconsistentModel] at impossible

theorem inconsistent_model_cannot_have_target : IsEmpty (ResolvedVariationalTarget inconsistentModel) :=
  ResolvedVariationalTarget.isEmpty_of_no_solution inconsistent_model_no_solution

private def realWorld : World where
  Carrier := ℝ
  assumptions := []
  consistent := by simp
  nonempty := ⟨0⟩
  authority := .mathematical

private noncomputable def zeroRealization : VariationalRealization zeroModel realWorld where
  state := fun r => r
  solves := by
    intro r
    apply (GeoLean.Scientific.VariationalTransport.mem_solutionSet zeroModel.problem r).mpr
    intro test
    simp [zeroModel]

theorem inhabited_world_realizes_target :
    ∃ state : realWorld.Carrier, zeroTarget.output (zeroRealization.state state) ∈ zeroTarget.values :=
  zeroTarget.world_realizes_value zeroRealization

theorem inconsistent_model_cannot_realize_world (world : World) :
    IsEmpty (VariationalRealization inconsistentModel world) :=
  ⟨fun realization => inconsistent_model_no_solution realization.actual_solution_exists⟩

private noncomputable def destinationModel : VariationalModel ℝ :=
  ⟨⟨"transported-zero-model", 0⟩, ⟨0, 0⟩⟩

private noncomputable def checkedTransport :
    GeoLean.Scientific.VariationalTransport.Transport zeroModel.problem destinationModel.problem where
  map := ContinuousLinearEquiv.refl ℝ ℝ
  formScale := 1
  nonzero := one_ne_zero
  form := by intro u v; simp [zeroModel, destinationModel]
  load := by intro v; simp [zeroModel, destinationModel]

private noncomputable def doubledOutput : ℝ →L[ℝ] ℝ :=
  (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ

private noncomputable def doubleValue (value : ℝ) : ℝ := 2 * value

private theorem doubling_matches_output (state : ℝ) (_ : state ∈ zeroModel.solutionSet) :
    doubledOutput (checkedTransport.map state) = doubleValue (zeroTarget.output state) := by
  simp [doubledOutput, checkedTransport, doubleValue, zeroTarget, smul_eq_mul]

private theorem doubling_injective : Set.InjOn doubleValue zeroTarget.values := by
  intro first _ second _ same
  unfold doubleValue at same
  linarith

private def transportedTargetSource : SourceIndex := ⟨"doubled-identity-qoi", 0⟩

private noncomputable def transportedTarget : ResolvedVariationalTarget destinationModel :=
  zeroTarget.transportOutput checkedTransport transportedTargetSource doubledOutput doubleValue
    doubling_matches_output doubling_injective

theorem checked_transport_preserves_mode_and_output_image :
    transportedTarget.source = transportedTargetSource ∧
      transportedTarget.mode = .setValued ∧
      transportedTarget.values = doubleValue '' zeroTarget.values ∧
      (2 : ℝ) ∈ transportedTarget.values := by
  have exactTarget := zeroTarget.transportOutput_exact checkedTransport transportedTargetSource
    doubledOutput doubleValue doubling_matches_output doubling_injective
  refine ⟨exactTarget.1, exactTarget.2.1, exactTarget.2.2, ?_⟩
  change (2 : ℝ) ∈ (zeroTarget.transportOutput checkedTransport transportedTargetSource
    doubledOutput doubleValue doubling_matches_output doubling_injective).values
  rw [exactTarget.2.2]
  exact ⟨1, realized 1, by norm_num [doubleValue]⟩

theorem constant_output_map_collapses_distinct_values :
    ¬ Set.InjOn (fun _ : ℝ => (0 : ℝ)) zeroTarget.values := by
  intro injective
  exact zero_ne_one (injective (realized 0) (realized 1) rfl)

private def bytes (text : String) : List UInt8 := text.toUTF8.data.toList
private def limits : GeoLean.Wire.Limits := {bytes := 512, depth := 8, nodes := 128}
private def setBytes := bytes (include_str "../../fixtures/variational_target/set-target.json")
private def setRequestBytes := bytes (include_str "../../fixtures/variational_target/set-target-request.json")
private def setSource : SourceIndex :=
  ⟨"sha256:6e5ec1cebf4c990164e437c93160e86aa47457bf7a039e37880d2ea619d90ac9", setBytes.length⟩
private def setRequest : ChartRequest :=
  ⟨"scientific-declaration", "sha256:00fb237b67e22217d5d3400d042d66c94c55378f04f7de3ae4cbe8f8fb22d123",
    "mathematical", [], setSource.digest⟩
private def setDeclaration : TargetDeclaration :=
  ⟨"identity-output", "zero-model", [0, 0, 0, 0, 0, 0, 0], "set-valued", "zero-state", none,
    by decide, by decide⟩

private def originalSet :
    OriginalTargetCertificate setBytes setRequestBytes limits setSource.digest setDeclaration setRequest :=
  ⟨by decide +kernel, by decide +kernel⟩

private def selectedModel (name : String) : Option SourceIndex :=
  if name = "zero-model" then some modelSource else none

private noncomputable def setWitness : VariationalTargetWitness zeroModel (ContinuousLinearMap.id ℝ ℝ) :=
  ⟨"zero-state", none, .setValued, ⟨0, realized 0⟩⟩

private noncomputable def selectedSetTarget : ResolvedVariationalTarget zeroModel :=
  ⟨setSource, ContinuousLinearMap.id ℝ ℝ, setWitness.mode, setWitness.valid⟩

theorem original_set_target_retains_both_actual_values :
    originalSet.resolveVariational setSource setRequest.target selectedModel {} setWitness = some selectedSetTarget ∧
      selectedSetTarget.mode = .setValued ∧ 0 ∈ selectedSetTarget.values ∧ 1 ∈ selectedSetTarget.values := by
  refine ⟨?_, rfl, realized 0, realized 1⟩
  unfold OriginalTargetCertificate.resolveVariational
  exact if_pos (by decide +kernel)

private def uniqueBytes := bytes (include_str "../../fixtures/variational_target/unique-target.json")
private def uniqueRequestBytes := bytes (include_str "../../fixtures/variational_target/unique-target-request.json")
private def uniqueSource : SourceIndex :=
  ⟨"sha256:baa445bcfd8e07831f2280736819223a2e77abc54c55ab6f478823003de83f65", uniqueBytes.length⟩
private def uniqueRequest : ChartRequest :=
  ⟨"scientific-declaration", "sha256:0b7046c5a58ad28ec785f3aba7f8b36efa19290d14ed5a939a993269c9ff6c92",
    "mathematical", [], uniqueSource.digest⟩
private def uniqueDeclaration : TargetDeclaration :=
  ⟨"zero-output", "zero-model", [0, 0, 0, 0, 0, 0, 0], "unique", "zero-state", some "constant-output",
    by decide, by decide⟩
private def originalUnique :
    OriginalTargetCertificate uniqueBytes uniqueRequestBytes limits uniqueSource.digest uniqueDeclaration uniqueRequest :=
  ⟨by decide +kernel, by decide +kernel⟩

private noncomputable def constantWitness : VariationalTargetWitness zeroModel (0 : ℝ →L[ℝ] ℝ) :=
  ⟨"zero-state", some "constant-output", .unique, by
    refine ⟨0, ⟨0, ?_, by simp⟩, ?_⟩
    · intro test
      simp [zeroModel]
    · rintro _ ⟨state, _, rfl⟩
      simp⟩

private noncomputable def selectedUniqueTarget : ResolvedVariationalTarget zeroModel :=
  ⟨uniqueSource, 0, constantWitness.mode, constantWitness.valid⟩

theorem original_unique_target_uses_actual_singleton :
    originalUnique.resolveVariational uniqueSource uniqueRequest.target selectedModel {} constantWitness =
      some selectedUniqueTarget ∧ selectedUniqueTarget.mode = .unique ∧ ∃! value, value ∈ selectedUniqueTarget.values := by
  refine ⟨?_, rfl, constantWitness.valid⟩
  unfold OriginalTargetCertificate.resolveVariational
  exact if_pos (by decide +kernel)

theorem original_unique_request_refuses_set_witness :
    (originalUnique.resolveVariational uniqueSource uniqueRequest.target selectedModel {} setWitness).isNone = true := by
  decide +kernel

theorem identity_output_has_no_unique_witness
    (witness : VariationalTargetWitness zeroModel (ContinuousLinearMap.id ℝ ℝ)) :
    witness.mode ≠ .unique := by
  let candidate : ResolvedVariationalTarget zeroModel :=
    ⟨setSource, ContinuousLinearMap.id ℝ ℝ, witness.mode, witness.valid⟩
  have exactMode : witness.mode = .setValued :=
    candidate.nonunique_requires_setValued (realized 0) (realized 1) zero_ne_one
  simp [exactMode]

theorem original_target_refuses_foreign_model :
    (originalSet.resolveVariational setSource setRequest.target (fun _ => some inconsistentModel.source)
      {} setWitness).isNone = true := by
  decide +kernel

theorem original_target_refuses_changed_output_unit :
    (originalSet.resolveVariational setSource setRequest.target selectedModel
      {length := 1} setWitness).isNone = true := by
  decide +kernel

theorem original_target_refuses_foreign_witness_and_request :
    (originalSet.resolveVariational setSource setRequest.target selectedModel {}
      {setWitness with existence := "foreign-state"}).isNone = true ∧
    (originalSet.resolveVariational setSource uniqueRequest.target selectedModel {} setWitness).isNone = true := by
  decide +kernel

private def worldBytes := bytes (include_str "../../fixtures/variational_target/world.json")
private def worldRequestBytes := bytes (include_str "../../fixtures/variational_target/world-request.json")
private def observedSource : SourceIndex :=
  ⟨"sha256:67b4ab6cf5f5c7e98d17cdb5d29aaa6214e4e22338ddd4c9b2751ee2ec267beb", worldBytes.length⟩
private def observedRequest : ChartRequest :=
  ⟨"scientific-declaration", "sha256:f296dec2a78f2842ae0a362b76be223bdcd19742b5484aa02c894aebfd47c692",
    "empirical", [], observedSource.digest⟩
private def observedDeclaration : WorldDeclaration :=
  ⟨"observed-world", ["registered-zero-state"], "observed-state", "empirical",
    by decide, by decide, by decide⟩
private def originalWorld :
    OriginalWorldCertificate worldBytes worldRequestBytes limits observedSource.digest observedDeclaration observedRequest :=
  ⟨by decide +kernel, by decide +kernel⟩

private def assumptionMeaning (name : String) : Prop :=
  name = "registered-zero-state" ∧ 0 ∈ zeroModel.solutionSet

private def observedWorld : World where
  Carrier := ℝ
  assumptions := [assumptionMeaning "registered-zero-state"]
  consistent := by
    intro assumption member
    have exactAssumption := List.mem_singleton.mp member
    subst assumption
    exact ⟨rfl, zeroRealization.solves (0 : ℝ)⟩
  nonempty := ⟨0⟩
  authority := .empirical

private noncomputable def observedRealization : VariationalRealization zeroModel observedWorld :=
  ⟨fun value => value, fun value => zeroRealization.solves value⟩

private def fixtureReview (source : SourceIndex) (witness : String)
    (realization : VariationalRealization zeroModel observedWorld) : Prop :=
  source = observedSource ∧ witness = "observed-state" ∧ realization.state (0 : ℝ) = 0

private theorem checkedWorld :
    originalWorld.RealizesVariational observedSource observedRequest.target assumptionMeaning
      observedRealization fixtureReview :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, ⟨rfl, rfl, rfl⟩⟩

theorem original_world_reaches_selected_set_target :
    selectedSetTarget.source = setSource ∧ selectedSetTarget.mode = .setValued ∧
      fixtureReview observedSource "observed-state" observedRealization ∧
      ∃ member : observedWorld.Carrier,
        (ContinuousLinearMap.id ℝ ℝ) (observedRealization.state member) ∈
          zeroModel.outputTarget (ContinuousLinearMap.id ℝ ℝ) :=
  checkedWorld.reachesOriginalTarget originalSet original_set_target_retains_both_actual_values.1

theorem distinct_original_world_outputs_require_set_valued_declaration :
    selectedSetTarget.mode = .setValued ∧ setDeclaration.mode = "set-valued" ∧
      fixtureReview observedSource "observed-state" observedRealization :=
  checkedWorld.distinctOutputs_force_setValued originalSet
    original_set_target_retains_both_actual_values.1 (0 : ℝ) (1 : ℝ) zero_ne_one

theorem default_math_world_cannot_qualify :
    ¬ originalWorld.RealizesVariational observedSource observedRequest.target assumptionMeaning
      zeroRealization (fun _ _ _ => True) :=
  fun checked => checked.assumptions_nonempty rfl

theorem world_without_independent_check_cannot_qualify :
    ¬ originalWorld.RealizesVariational observedSource observedRequest.target assumptionMeaning
      observedRealization (fun _ _ _ => False) :=
  fun checked => checked.witness_checked

private def scopedModel (source : SourceIndex) (label : String) : Model :=
  let frame : CoordinateFrame := ⟨⟨label ++ "-frame", 0⟩, "root-frame", 1⟩
  let domain : Domain := ⟨⟨label ++ "-domain", 0⟩, frame, label ++ "-region", .none⟩
  let boundary : Boundary := ⟨⟨label ++ "-boundary", 0⟩, domain, ["wall"]⟩
  let space : ScientificSpace := ⟨⟨label ++ "-space", 0⟩, 1, {}, frame, domain, boundary, by decide⟩
  let law : ProbabilityLaw := ⟨⟨label ++ "-law", 0⟩, "finite", space, space⟩
  ⟨source, space, law, boundary, [], []⟩

private def originScope := scopedModel modelSource "origin"
private def destinationScope := scopedModel ⟨"transported-zero-model", 0⟩ "destination"

private def resolveTransportModel (name : String) : Option SourceIndex :=
  if name = "zero-model" then some originScope.source
  else if name = "transported-model" then some destinationScope.source else none

private def copyReference (role : ModelTransportRole) (name : String) : String :=
  if name = (role.reference originScope).digest then (role.reference destinationScope).digest else name

private def selectedReferenceMaps : Transport originScope destinationScope :=
  (Transport.check originScope destinationScope (copyReference .frame) (copyReference .domain)
      (copyReference .law) (copyReference .boundary)).get (by decide +kernel)

private def approveTransport (role : ModelTransportRole) (name : String)
    (first second : SourceIndex) : Bool :=
  decide (name = role.field ++ "-witness" ∧ first = role.reference originScope ∧
    second = role.reference destinationScope)

private def transportBytes := bytes (include_str "../../fixtures/variational_transport/transport.json")
private def transportRequestBytes := bytes (include_str "../../fixtures/variational_transport/transport-request.json")
private def transportSource : SourceIndex :=
  ⟨"sha256:f51f14643604baaceb3fe2f70f53efbe0cf13aaba52b2896f92cfe79d727b54e", transportBytes.length⟩
private def transportRequest : ChartRequest :=
  ⟨"scientific-declaration", "sha256:d1c69ca0eb72f7e8a490be36eb7c3234027db7bba07b8a9ea07105d03714848a",
    "mathematical", [], transportSource.digest⟩
private def transportWitnesses : List (String × String) :=
  [("boundary", "boundary-witness"), ("dimension", "equal"), ("domain", "domain-witness"),
    ("frame", "frame-witness"), ("law", "law-witness")]
private def transportDeclaration : TransportDeclaration :=
  ⟨"transport-original", "zero-model", "transported-model", transportWitnesses⟩
private def originalTransport :
    OriginalTransportCertificate transportBytes transportRequestBytes limits transportSource.digest
      transportDeclaration transportRequest :=
  ⟨by decide +kernel, by decide +kernel⟩

private def checkedOriginalTransport :=
  originalTransport.checkModels transportSource transportRequest.target resolveTransportModel
    selectedReferenceMaps approveTransport

theorem original_model_transport_selects_all_witnesses : checkedOriginalTransport.isSome = true := by decide +kernel

private def approvedStateMap (source : SourceIndex) (role : ModelTransportRole) (name : String)
    (first second : SourceIndex) (map : ℝ ≃L[ℝ] ℝ) : Prop :=
  source = transportSource ∧ approveTransport role name first second = true ∧
    map = ContinuousLinearEquiv.refl ℝ ℝ

private theorem actual_map_matches_roles (role : ModelTransportRole) (name : String)
    (_selected : transportDeclaration.witness.lookup role.field = some name)
    (approved : approveTransport role name (role.reference originScope) (role.reference destinationScope) = true) :
    approvedStateMap transportSource role name (role.reference originScope) (role.reference destinationScope)
      checkedTransport.map :=
  ⟨rfl, approved, rfl⟩

private def destinationBytes := bytes (include_str "../../fixtures/variational_transport/destination-target.json")
private def destinationRequestBytes :=
  bytes (include_str "../../fixtures/variational_transport/destination-target-request.json")
private def destinationSource : SourceIndex :=
  ⟨"sha256:25152ecd47a071b0fe4349d5ad7c0eeeeb8f55a464c32c9de571b097890694a9", destinationBytes.length⟩
private def destinationRequest : ChartRequest :=
  ⟨"scientific-declaration", "sha256:e7d9d162dc5fed73d707e9e174168b6b1a2b9ca4e87d7658cfe676825cb269bf",
    "mathematical", [], destinationSource.digest⟩
private def destinationDeclaration : TargetDeclaration :=
  ⟨"doubled-output", "transported-model", [0, 0, 0, 0, 0, 0, 0], "set-valued",
    "transported-zero-state", none, by decide, by decide⟩
private def originalDestination :
    OriginalTargetCertificate destinationBytes destinationRequestBytes limits destinationSource.digest
      destinationDeclaration destinationRequest :=
  ⟨by decide +kernel, by decide +kernel⟩

private noncomputable def transportedSelection :=
  selectedSetTarget.transportOutput checkedTransport destinationSource doubledOutput doubleValue
    doubling_matches_output doubling_injective

private noncomputable def destinationWitness : VariationalTargetWitness destinationModel doubledOutput :=
  ⟨"transported-zero-state", none, transportedSelection.mode, transportedSelection.mode_valid⟩

theorem original_transport_reaches_exact_destination_target :
    originalDestination.resolveVariational destinationSource destinationRequest.target
        resolveTransportModel {} destinationWitness = some transportedSelection ∧
      transportedSelection.mode = selectedSetTarget.mode ∧
      transportedSelection.values = doubleValue '' selectedSetTarget.values ∧
      (2 : ℝ) ∈ transportedSelection.values := by
  have bound := checkedOriginalTransport.get original_model_transport_selects_all_witnesses
  have image := bound.transportTarget_exact rfl rfl selectedSetTarget checkedTransport
    actual_map_matches_roles destinationSource doubledOutput doubleValue doubling_matches_output doubling_injective
  obtain ⟨_, _, _, _, _, mode, values⟩ := image
  refine ⟨?_, mode, values, ?_⟩
  · unfold OriginalTargetCertificate.resolveVariational
    exact if_pos (by decide +kernel)
  · change (2 : ℝ) ∈
      (selectedSetTarget.transportOutput checkedTransport destinationSource doubledOutput doubleValue
        doubling_matches_output doubling_injective).values
    rw [values]
    exact ⟨1, realized 1, by norm_num [doubleValue]⟩

private def foreignLawBytes := bytes (include_str "../../fixtures/variational_transport/foreign-law.json")
private def foreignLawRequestBytes := bytes (include_str "../../fixtures/variational_transport/foreign-law-request.json")
private def foreignLawSource : SourceIndex :=
  ⟨"sha256:3e905c53358387be066849825a8530cf905daea7b32630c24ee9950fc218b89d", foreignLawBytes.length⟩
private def foreignLawRequest : ChartRequest :=
  ⟨"scientific-declaration", "sha256:ca1770d0e681f1ce021af4ba1bf16ba691ddf21ae1fca9bf8cec7ae5c549fc0b",
    "mathematical", [], foreignLawSource.digest⟩
private def foreignLawDeclaration : TransportDeclaration :=
  let changed := transportWitnesses.map (fun pair => (pair.1, if pair.1 = "law" then "foreign-law" else pair.2))
  {transportDeclaration with witness := changed}
private def originalForeignLaw :
    OriginalTransportCertificate foreignLawBytes foreignLawRequestBytes limits foreignLawSource.digest
      foreignLawDeclaration foreignLawRequest :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem original_transport_refuses_foreign_law :
    (originalForeignLaw.checkModels foreignLawSource foreignLawRequest.target resolveTransportModel
      selectedReferenceMaps approveTransport).isNone = true := by
  decide +kernel

theorem original_transport_refuses_foreign_destination :
    (originalTransport.checkModels transportSource transportRequest.target (fun _ => some originScope.source)
      selectedReferenceMaps approveTransport).isNone = true := by
  decide +kernel

theorem original_transport_refuses_unapproved_boundary :
    (originalTransport.checkModels transportSource transportRequest.target resolveTransportModel selectedReferenceMaps
      (fun role name first second => decide (role ≠ .boundary) && approveTransport role name first second)).isNone = true := by
  decide +kernel

private noncomputable def foreignStateTransport :
    GeoLean.Scientific.VariationalTransport.Transport zeroModel.problem destinationModel.problem where
  map := ContinuousLinearEquiv.neg ℝ
  formScale := 1
  nonzero := one_ne_zero
  form := by intro u v; simp [zeroModel, destinationModel]
  load := by intro v; simp [zeroModel, destinationModel]

theorem original_transport_refuses_foreign_state_map :
    ¬ approvedStateMap transportSource .frame "frame-witness" (ModelTransportRole.frame.reference originScope)
      (ModelTransportRole.frame.reference destinationScope) foreignStateTransport.map := by
  intro approved
  have atOne := congrArg (fun (map : ℝ ≃L[ℝ] ℝ) => map 1) approved.2.2
  have impossible : (-1 : ℝ) = 1 := by simpa [foreignStateTransport] using atOne
  linarith

#print axioms zero_model_target_is_set_valued
#print axioms inconsistent_model_cannot_have_target
#print axioms inhabited_world_realizes_target
#print axioms inconsistent_model_cannot_realize_world
#print axioms checked_transport_preserves_mode_and_output_image
#print axioms constant_output_map_collapses_distinct_values
#print axioms original_set_target_retains_both_actual_values
#print axioms original_unique_target_uses_actual_singleton
#print axioms original_unique_request_refuses_set_witness
#print axioms identity_output_has_no_unique_witness
#print axioms original_target_refuses_foreign_model
#print axioms original_target_refuses_changed_output_unit
#print axioms original_target_refuses_foreign_witness_and_request
#print axioms original_world_reaches_selected_set_target
#print axioms distinct_original_world_outputs_require_set_valued_declaration
#print axioms default_math_world_cannot_qualify
#print axioms world_without_independent_check_cannot_qualify
#print axioms original_model_transport_selects_all_witnesses
#print axioms original_transport_reaches_exact_destination_target
#print axioms original_transport_refuses_foreign_law
#print axioms original_transport_refuses_foreign_destination
#print axioms original_transport_refuses_unapproved_boundary
#print axioms original_transport_refuses_foreign_state_map
end GeoLean.VariationalTargetFixture

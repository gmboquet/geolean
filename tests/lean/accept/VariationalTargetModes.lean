import GeoLean.General.ScientificTypes

namespace GeoLean.VariationalTargetFixture
open GeoLean.General GeoLean.FEM.Variational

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

#print axioms zero_model_target_is_set_valued
#print axioms inconsistent_model_cannot_have_target
#print axioms inhabited_world_realizes_target
#print axioms inconsistent_model_cannot_realize_world
#print axioms checked_transport_preserves_mode_and_output_image
#print axioms constant_output_map_collapses_distinct_values
end GeoLean.VariationalTargetFixture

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

#print axioms zero_model_target_is_set_valued
#print axioms inconsistent_model_cannot_have_target
#print axioms inhabited_world_realizes_target
#print axioms inconsistent_model_cannot_realize_world
end GeoLean.VariationalTargetFixture

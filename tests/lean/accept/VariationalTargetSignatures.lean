import GeoLean.General.ScientificTypes
import GeoLean.Scientific.TypedFEM

namespace GeoLean.VariationalTargetSignature
open GeoLean.General GeoLean.FEM

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {model : VariationalModel V}

theorem distinctOutputs (target : ResolvedVariationalTarget model)
    {first second : ℝ} (firstMember : first ∈ model.outputTarget target.output)
    (secondMember : second ∈ model.outputTarget target.output) (distinct : first ≠ second) :
    target.mode = .setValued :=
  target.nonunique_requires_setValued firstMember secondMember distinct

theorem actualState (target : ResolvedVariationalTarget model) :
    (model.outputTarget target.output).Nonempty ∧ model.solutionSet.Nonempty :=
  ⟨target.values_nonempty, target.actual_solution_exists⟩

theorem noSolution (empty : ¬ model.solutionSet.Nonempty) : IsEmpty (ResolvedVariationalTarget model) :=
  ResolvedVariationalTarget.isEmpty_of_no_solution empty

theorem worldState {world : World} (realization : VariationalRealization model world) :
    model.solutionSet.Nonempty :=
  realization.actual_solution_exists

theorem worldOutput {world : World} (target : ResolvedVariationalTarget model)
    (realization : VariationalRealization model world) :
    ∃ member : world.Carrier, target.output (realization.state member) ∈ model.outputTarget target.output :=
  target.world_realizes_value realization

theorem fixed_fem_input_retains_target
    (claim : GeoLean.Scientific.TypedFEM.IntegralClaim)
    {d : Nat} (good : claim.base.family.model.Good d)
    (firstSlab secondSlab : MeshVariationalBridge.Slab (claim.base.family.model.mesh good))
    (parameter : Fin claim.base.family.model.parameterCount → ℝ) :
    let first := {claim with base := {claim.base with
      family := {claim.base.family with candidate := ⟨[[0]]⟩, radius := 0}
      radius := 1}}
    let second := {claim with base := {claim.base with
      family := {claim.base.family with candidate := ⟨[[1]]⟩, radius := 2}
      radius := 3}}
    first.declaration = second.declaration ∧
      (first.Compatible d ↔ second.Compatible d) ∧
      first.base.target good secondSlab parameter = second.base.target good secondSlab parameter := by
  have first := claim.target_after_numerical_update ⟨[[0]]⟩ 0 1 good firstSlab secondSlab parameter
  have second := claim.target_after_numerical_update ⟨[[1]]⟩ 2 3 good firstSlab secondSlab parameter
  exact ⟨first.1.trans second.1.symm, first.2.1.trans second.2.1.symm, first.2.2.trans second.2.2.symm⟩

#print axioms distinctOutputs
#print axioms actualState
#print axioms noSolution
#print axioms worldState
#print axioms worldOutput
#print axioms fixed_fem_input_retains_target

end GeoLean.VariationalTargetSignature

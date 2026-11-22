import GeoLean.General.ScientificTypes

namespace GeoLean.VariationalTargetSignature
open GeoLean.General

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

#print axioms distinctOutputs
#print axioms actualState
#print axioms noSolution
#print axioms worldState
#print axioms worldOutput

end GeoLean.VariationalTargetSignature

import GeoLean.Statistics.DiscoveryEvidenceAuthority
import GeoLean.Statistics.IdentifiedSetTarget

/-! Entity identification over the exact separately selected competing class. -/
namespace GeoLean.Statistics.DiscoverySignificance

open GeoLean.General (SourceIndex)

variable {request : Declaration} {run : Run}

/-- The comparison family and compatibility conditions are scientific premises
whose original authorities are separate from the test of the null. -/
structure EntityProblem (Model Reading : Type*) (observed : ObservedEvidence request run) where
  selectionOriginal : SourceIndex
  competingClass : SourceIndex
  adequacyReview : SourceIndex
  observationOriginal : SourceIndex
  observation_exact : observationOriginal = observed.measurement
  predictionRule : SourceIndex
  compatibility : IdentifiedSetTarget.Inverse Model Reading
  entity : Model → SourceIndex

variable {Model Reading : Type*} {observed : ObservedEvidence request run}

def EntityProblem.possibleIdentities (problem : EntityProblem Model Reading observed) : Set SourceIndex :=
  problem.entity '' problem.compatibility.solutions

theorem EntityProblem.compatible_identity_iff (problem : EntityProblem Model Reading observed) (entity : SourceIndex) :
    entity ∈ problem.possibleIdentities ↔
      ∃ model ∈ problem.compatibility.admissible,
        problem.compatibility.forward model ∈ problem.compatibility.measurements ∧ problem.entity model = entity := by
  constructor
  · rintro ⟨model, compatible, equal⟩
    obtain ⟨admitted, fits⟩ := (problem.compatibility.solution_iff model).mp compatible
    exact ⟨model, admitted, fits, equal⟩
  · rintro ⟨model, admitted, fits, equal⟩
    exact ⟨model, (problem.compatibility.solution_iff model).mpr ⟨admitted, fits⟩, equal⟩

structure Identification (problem : EntityProblem Model Reading observed) (entity : SourceIndex) where
  discriminationOriginal : SourceIndex
  separate_claim : discriminationOriginal ≠ observed.analysis
  consistent : problem.compatibility.solutions.Nonempty
  agrees : ∀ model ∈ problem.compatibility.solutions, problem.entity model = entity

theorem Identification.exact_singleton {problem : EntityProblem Model Reading observed} {entity : SourceIndex}
    (identified : Identification problem entity) :
    problem.possibleIdentities = {entity} := by
  ext possibility
  constructor
  · rintro ⟨model, present, equal⟩
    exact Set.mem_singleton_iff.mpr (equal.symm.trans (identified.agrees model present))
  · intro present
    rw [Set.mem_singleton_iff] at present
    obtain ⟨model, compatible⟩ := identified.consistent
    exact ⟨model, compatible, (identified.agrees model compatible).trans present.symm⟩

theorem Identification.compatible_witness {problem : EntityProblem Model Reading observed} {entity : SourceIndex}
    (identified : Identification problem entity) :
    ∃ model ∈ problem.compatibility.admissible,
      problem.compatibility.forward model ∈ problem.compatibility.measurements ∧ problem.entity model = entity := by
  apply (problem.compatible_identity_iff entity).mp
  rw [identified.exact_singleton]
  exact Set.mem_singleton _

structure Ambiguity (problem : EntityProblem Model Reading observed) where
  rivalOriginal : SourceIndex
  first : Model
  second : Model
  first_fits : first ∈ problem.compatibility.solutions
  second_fits : second ∈ problem.compatibility.solutions
  distinct_identity : problem.entity first ≠ problem.entity second

theorem Ambiguity.refutes_identification {problem : EntityProblem Model Reading observed}
    (rivals : Ambiguity problem) (entity : SourceIndex) : ¬ Nonempty (Identification problem entity) := by
  rintro ⟨identified⟩
  exact rivals.distinct_identity
    ((identified.agrees rivals.first rivals.first_fits).trans (identified.agrees rivals.second rivals.second_fits).symm)

theorem Ambiguity.coexists_with_observed_significance {problem : EntityProblem Model Reading observed}
    {report : TailReport request run} (statistical : ObservedSignificance observed report)
    (rivals : Ambiguity problem) :
    Nonempty (ObservedSignificance observed report) ∧ ∀ entity, ¬ Nonempty (Identification problem entity) :=
  ⟨⟨statistical⟩, rivals.refutes_identification⟩

#print axioms EntityProblem.compatible_identity_iff
#print axioms Identification.exact_singleton
#print axioms Identification.compatible_witness
#print axioms Ambiguity.refutes_identification
#print axioms Ambiguity.coexists_with_observed_significance

end GeoLean.Statistics.DiscoverySignificance

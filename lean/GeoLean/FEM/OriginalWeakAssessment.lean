import GeoLean.FEM.SourceWire

/-! The original-byte assessment uses the unique weak solution of the
checked model and the realized state of the original candidate. -/
namespace GeoLean.FEM.OriginalWeakAssessment

open Source Source.Wire

theorem checked_weak_value {packet request limits bits d requested}
    (certificate : OriginalCertificate packet request limits bits d requested) :
    Meaning packet request limits bits d requested ∧
    ∃ (good : requested.model.Good d)
      (state : DirichletGraph.Space d (requested.model.domain good))
      (defined : (requested.model.problem good).Defined),
      DirichletGraph.values (requested.model.domain good) state =
        requested.model.candidateValue good requested.candidate ∧
      (requested.model.problem good).IsSolution ((requested.model.problem good).value defined) ∧
      (∀ other, (requested.model.problem good).IsSolution other →
        other = (requested.model.problem good).value defined) ∧
      ‖(MeshVariationalBridge.gradient (requested.model.mesh good) (requested.model.diffusion : ℝ)
        requested.model.load (requested.model.positive good)).map
        ((requested.model.problem good).value defined - state)‖ ≤ (requested.radius : ℝ) ∧
      requested.model.diffusion⁻¹ * certificate.data.witness.residualSquared requested.model d ≤
        requested.radius ^ 2 := by
  obtain ⟨good, _, _, state, originalState, ⟨slab⟩, enclosed⟩ := certificate.sound.2
  let defined := (slab.stable (requested.model.diffusion : ℝ) requested.model.load
    (requested.model.positive good)).defined
  let problem := requested.model.problem good
  exact ⟨certificate.source_meaning, good, state, defined, originalState,
    problem.value_spec defined, fun other equation => problem.value_unique defined other equation,
    enclosed slab, certificate.computed_residual_bound.2⟩

#print axioms checked_weak_value

end GeoLean.FEM.OriginalWeakAssessment

import GeoLean.General.ScientificTypes

namespace GeoLean.VariationalTransportSignature
open GeoLean.General GeoLean.FEM.Variational

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
variable {p : Problem V} {q : Problem W}

theorem transported_states (transport : Scientific.VariationalTransport.Transport p q) :
    Scientific.VariationalTransport.solutionSet q =
      transport.map '' Scientific.VariationalTransport.solutionSet p :=
  transport.solutionSet

theorem transported_output (transport : Scientific.VariationalTransport.Transport p q)
    (source : V →L[ℝ] ℝ) (destination : W →L[ℝ] ℝ) (convert : ℝ → ℝ)
    (checked : ∀ state ∈ Scientific.VariationalTransport.solutionSet p,
      destination (transport.map state) = convert (source state)) :
    Scientific.VariationalTransport.outputTarget q destination =
      convert '' Scientific.VariationalTransport.outputTarget p source :=
  transport.outputTarget_image source destination convert checked

theorem transported_mode (mode : TargetMode) (outputs : Set ℝ)
    (convert : ℝ → ℝ) (injective : Set.InjOn convert outputs) :
    mode.Valid (convert '' outputs) ↔ mode.Valid outputs :=
  mode.valid_image_iff injective

theorem resolved_target {source : VariationalModel V} {destination : VariationalModel W}
    (target : ResolvedVariationalTarget source)
    (transport : Scientific.VariationalTransport.Transport source.problem destination.problem)
    (origin : SourceIndex) (output : W →L[ℝ] ℝ) (convert : ℝ → ℝ)
    (checked : ∀ state ∈ source.solutionSet, output (transport.map state) = convert (target.output state))
    (injective : Set.InjOn convert target.values) :
    let result := target.transportOutput transport origin output convert checked injective
    result.source = origin ∧ result.mode = target.mode ∧
      destination.outputTarget result.output = convert '' source.outputTarget target.output :=
  target.transportOutput_exact transport origin output convert checked injective

#print axioms transported_states
#print axioms transported_output
#print axioms transported_mode
#print axioms resolved_target

end GeoLean.VariationalTransportSignature

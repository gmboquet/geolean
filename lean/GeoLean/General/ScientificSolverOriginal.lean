import GeoLean.General.ScientificSolverAssembly

/-! Both original solver documents witness the independently selected
scientific approximation and its accepted arithmetic. -/
namespace GeoLean.General.ScientificSolverOriginal

open GeoLean.Wire LinearSystem SolverSource SolverReplay ScientificSolverAssembly

theorem original_documents_agree_with_assembly {Model : Type} {assemble : Model → Option Approximation}
    {selected submitted : Selection Model} {packet request limits bits result}
    (checked : Checked assemble selected submitted packet request limits bits result) :
    ∃ packetValue requestValue,
      Grammar.ByteDocument packet packetValue ∧ Grammar.Admissible limits packet packetValue ∧
      decodeWitness bits packetValue = some result.witness ∧
      Grammar.ByteDocument request requestValue ∧ Grammar.Admissible limits request requestValue ∧
      decodeClaim bits requestValue = some selected.request ∧
      submitted.sources = selected.sources ∧
      assemble selected.model = some result.witness.linear.approximation ∧ result.witness.arithmetic := by
  obtain ⟨packetValue, packetBytes, packetAdmission, decodedPacket⟩ := checked.solver.packet
  obtain ⟨requestValue, requestBytes, requestAdmission, decodedRequest⟩ := checked.solver.request
  refine ⟨packetValue, requestValue, packetBytes, packetAdmission, decodedPacket, requestBytes,
    requestAdmission, ?_, congrArg Selection.sources checked.source_exact, ?_, checked.solver.arithmetic⟩
  · simpa only [checked.request_exact] using decodedRequest
  · rw [checked.solver.exactProblem, checked.request_exact]
    exact checked.assembled

#print axioms original_documents_agree_with_assembly

end GeoLean.General.ScientificSolverOriginal

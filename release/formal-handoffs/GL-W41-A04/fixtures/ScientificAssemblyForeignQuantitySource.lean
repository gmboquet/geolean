import ScientificSolverAssembly

namespace ScientificAssemblyForeignQuantitySource

open GeoLean.General.ScientificSolverAssembly
open private GeoLean.ScientificSolverAssemblyFixture.Model GeoLean.ScientificSolverAssemblyFixture.selected
  GeoLean.ScientificSolverAssemblyFixture.assemble GeoLean.ScientificSolverAssemblyFixture.packet
  GeoLean.ScientificSolverAssemblyFixture.request GeoLean.ScientificSolverAssemblyFixture.limits
  GeoLean.ScientificSolverAssemblyFixture.originalReplay from ScientificSolverAssembly

private abbrev selected := GeoLean.ScientificSolverAssemblyFixture.selected
private abbrev assemble := GeoLean.ScientificSolverAssemblyFixture.assemble
private abbrev packet := GeoLean.ScientificSolverAssemblyFixture.packet
private abbrev request := GeoLean.ScientificSolverAssemblyFixture.request
private abbrev limits := GeoLean.ScientificSolverAssemblyFixture.limits

private def foreign : Selection GeoLean.ScientificSolverAssemblyFixture.Model :=
  { selected with sources := { selected.sources with quantity := ⟨"rejected-affine-quantity", 37⟩ } }

theorem exact_model_and_request_are_unchanged :
    foreign.model = selected.model ∧ foreign.request = selected.request := ⟨rfl, rfl⟩

private theorem refuse_changed_selection {Model : Type} [DecidableEq Model]
    (build : Model → Option GeoLean.General.LinearSystem.Approximation)
    {chosen submitted : Selection Model} {originalPacket originalRequest resource bits result}
    (accepted : GeoLean.General.SolverReplay.replay originalPacket originalRequest resource bits = .ok result)
    (different : submitted ≠ chosen) :
    replayScientific build chosen submitted originalPacket originalRequest resource bits = .error .assembly := by
  unfold replayScientific
  split
  · rename_i reason refused
    rw [accepted] at refused
    contradiction
  · simp [check, different]

theorem foreign_quantity_source_is_refused :
    replayScientific assemble selected foreign packet request limits 4096 = .error .assembly := by
  have different : foreign ≠ selected := by
    intro same
    have digest := congrArg (fun input => input.sources.quantity.digest) same
    change "rejected-affine-quantity" = "selected-affine-quantity" at digest
    exact (by decide +kernel : "rejected-affine-quantity" ≠ "selected-affine-quantity") digest
  exact refuse_changed_selection assemble GeoLean.ScientificSolverAssemblyFixture.originalReplay different

#print axioms exact_model_and_request_are_unchanged
#print axioms foreign_quantity_source_is_refused

end ScientificAssemblyForeignQuantitySource

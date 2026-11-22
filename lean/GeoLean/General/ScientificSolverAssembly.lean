import GeoLean.General.ScientificTypes
import GeoLean.General.SolverReplay

namespace GeoLean.General.ScientificSolverAssembly
open GeoLean.General.LinearSystem GeoLean.General.SolverReplay

/-- Independently selected originals for the assembled scientific problem. -/
structure Sources where
  model : SourceIndex
  mesh : SourceIndex
  material : SourceIndex
  load : SourceIndex
  quantity : SourceIndex
  deriving DecidableEq

structure Selection (Model : Type) where
  sources : Sources
  model : Model
  request : Claim
  deriving DecidableEq

structure Checked {Model : Type} (assemble : Model → Option Approximation)
    (selected submitted : Selection Model) (originalPacket originalRequest : List UInt8)
    (limits : GeoLean.Wire.Limits) (bits : Nat) (result : Result) : Type where
  source_exact : submitted = selected
  assembled : assemble selected.model = some selected.request.approximation
  request_exact : result.requested = selected.request
  solver : Consequences originalPacket originalRequest limits bits result

/-- Match the source selection and the checked solve to a fresh assembly of the selected model. -/
def check {Model : Type} [DecidableEq Model] (assemble : Model → Option Approximation)
    (selected submitted : Selection Model) {originalPacket originalRequest limits bits result}
    (replayed : Consequences originalPacket originalRequest limits bits result) :
    Option (Checked assemble selected submitted originalPacket originalRequest limits bits result) :=
  if exactBinding : submitted = selected ∧
      assemble selected.model = some selected.request.approximation ∧
      result.requested = selected.request then
    some ⟨exactBinding.1, exactBinding.2.1, exactBinding.2.2, replayed⟩
  else none

theorem check_accepts {Model : Type} [DecidableEq Model] (assemble : Model → Option Approximation)
    (selected submitted : Selection Model) {originalPacket originalRequest limits bits result}
    (replayed : Consequences originalPacket originalRequest limits bits result) :
    (check assemble selected submitted replayed).isSome = true ↔
      submitted = selected ∧ assemble selected.model = some selected.request.approximation ∧
        result.requested = selected.request := by
  unfold check
  split <;> simp_all

theorem Checked.scientific_request {Model : Type} {assemble : Model → Option Approximation}
    {selected submitted : Selection Model} {originalPacket originalRequest limits bits result}
    (checked : Checked assemble selected submitted originalPacket originalRequest limits bits result) :
    selected.request.denotation :=
  checked.request_exact ▸ checked.solver.solution

#print axioms check_accepts
#print axioms Checked.scientific_request

end GeoLean.General.ScientificSolverAssembly

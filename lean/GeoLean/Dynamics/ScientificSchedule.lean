import GeoLean.Dynamics.CoupledExchangeHistory
import GeoLean.Dynamics.ModelRelationLimits
import GeoLean.Wire.Fields
import Mathlib.Data.Matrix.Mul

/-! Exact admission boundaries for a scheduled coupled method and a static call. -/
namespace GeoLean.Dynamics.ScientificSchedule

open GeoLean.General (SourceIndex)
open CoupledExchangeHistory (ClockPath StageKey State peer)
open ModelRelationLimits (StaticSystem StaticAnswer)

structure Horizon where
  clock : SourceIndex
  initial : SourceIndex
  opening : ℚ
  closing : ℚ
  stages : List StageKey
  maximumStages : ℕ
  deriving DecidableEq

def Horizon.Valid (horizon : Horizon) : Prop :=
  0 < horizon.stages.length ∧ horizon.stages.length ≤ horizon.maximumStages ∧
    ClockPath horizon.opening horizon.closing horizon.stages

instance (horizon : Horizon) : Decidable horizon.Valid := by
  unfold Horizon.Valid
  infer_instance

theorem Horizon.positive_duration {horizon : Horizon} (valid : horizon.Valid) :
    horizon.opening < horizon.closing := by
  obtain ⟨nonempty, _, ordered⟩ := valid
  cases stages : horizon.stages with
  | nil => simp [stages] at nonempty
  | cons stage tail =>
    rw [stages] at ordered
    obtain ⟨starts, advances, remaining⟩ := ordered
    have closes := ClockPath.ordered remaining
    exact starts ▸ advances.trans_le closes

inductive Mode where
  | temporal (horizon : Horizon)
  | static (system : StaticSystem)
  deriving DecidableEq

structure Call where
  method : SourceIndex
  mode : Mode
  deriving DecidableEq

def Call.Admitted (call : Call) : Prop :=
  match call.mode with
  | .temporal horizon => horizon.Valid
  | .static _ => True

instance (call : Call) : Decidable call.Admitted := by
  cases mode : call.mode <;> simp only [Call.Admitted, mode] <;> infer_instance

inductive Failure where
  | callMismatch
  | invalidHorizon
  deriving DecidableEq, Repr

structure CheckedCall (selected submitted : Call) : Type where
  exact_call : submitted = selected
  admitted : selected.Admitted

def checkCall (selected submitted : Call) : Except Failure (CheckedCall selected submitted) :=
  if equal : submitted = selected then
    if admitted : selected.Admitted then
      .ok ⟨equal, admitted⟩
    else .error .invalidHorizon
  else .error .callMismatch

theorem CheckedCall.temporal_scope {selected submitted : Call} {horizon : Horizon}
    (checked : CheckedCall selected submitted) (kind : selected.mode = .temporal horizon) :
    submitted.mode = .temporal horizon ∧
      ClockPath horizon.opening horizon.closing horizon.stages ∧ horizon.opening < horizon.closing := by
  have valid : horizon.Valid := by simpa only [Call.Admitted, kind] using checked.admitted
  exact ⟨checked.exact_call ▸ kind, valid.2.2, Horizon.positive_duration valid⟩

theorem CheckedCall.static_scope {selected submitted : Call} {system : StaticSystem}
    (checked : CheckedCall selected submitted) (kind : selected.mode = .static system) :
    submitted.mode = .static system ∧ system.answer.Sound system :=
  ⟨checked.exact_call ▸ kind, system.answer_sound⟩

structure Signal where
  observable : SourceIndex
  unit : SourceIndex
  chart : SourceIndex
  deriving DecidableEq

structure Port where
  original : SourceIndex
  signal : Signal
  deriving DecidableEq

structure Component where
  model : SourceIndex
  input : Port
  output : Port
  deriving DecidableEq

structure Link where
  original : SourceIndex
  sender : Port
  receiver : Port
  deriving DecidableEq

structure Links where
  components : Fin 2 → Component
  incoming : Fin 2 → Link
  deriving DecidableEq

def Links.Valid (links : Links) : Prop :=
  (links.components 0).model ≠ (links.components 1).model ∧
    (links.incoming 0).original ≠ (links.incoming 1).original ∧
    ∀ component : Fin 2,
      (links.components component).input.original ≠ (links.components component).output.original ∧
      (links.incoming component).sender = (links.components (peer component)).output ∧
      (links.incoming component).receiver = (links.components component).input ∧
      (links.incoming component).sender.signal = (links.incoming component).receiver.signal

instance (links : Links) : Decidable links.Valid := by
  unfold Links.Valid
  infer_instance

theorem Links.incoming_signal {links : Links} (valid : links.Valid) (component : Fin 2) :
    (links.components (peer component)).output.signal = (links.components component).input.signal := by
  obtain ⟨_, sender, receiver, signals⟩ := valid.2.2 component
  rwa [sender, receiver] at signals

structure Operator where
  coefficients : Matrix (Fin 2) (Fin 2) ℚ
  offset : State
  deriving DecidableEq

/-- The diagonal is persistence. Each other entry weights the selected input port. -/
def Operator.model (operator : Operator) : CoupledExchangeHistory.Model :=
  ⟨fun i => operator.coefficients i i, fun i => operator.coefficients i (peer i), operator.offset⟩

theorem Operator.affine_matrix_exact (operator : Operator) (state : State) :
    operator.model.exact state = operator.coefficients.mulVec state + operator.offset := by
  have firstPeer : peer (0 : Fin 2) = 1 := by decide
  have secondPeer : peer (1 : Fin 2) = 0 := by decide
  have casesTwo : ∀ component : Fin 2, component = 0 ∨ component = 1 := by decide
  funext component
  simp only [Operator.model, CoupledExchangeHistory.Model.exact, CoupledExchangeHistory.Model.update,
    Matrix.mulVec, dotProduct, Pi.add_apply, Fin.sum_univ_two]
  rcases casesTwo component with rfl | rfl
  · rw [firstPeer]
  · rw [secondPeer]
    ring

/-- Decode the two rows and the two-component offset in their original order. -/
def decodeOperator (bits : ℕ) (value : GeoLean.Wire.Value) : Option Operator := do
  let fields ← GeoLean.Wire.Fields.object? ["matrix", "offset"] value
  let .array [.array [firstLeft, firstRight], .array [secondLeft, secondRight]] ←
    GeoLean.Wire.Fields.field? fields "matrix" | none
  let .array [firstOffset, secondOffset] ← GeoLean.Wire.Fields.field? fields "offset" | none
  let read := GeoLean.Wire.Fields.rational? bits
  let row0 : State := ![← read firstLeft, ← read firstRight]
  let row1 : State := ![← read secondLeft, ← read secondRight]
  return ⟨![row0, row1], ![← read firstOffset, ← read secondOffset]⟩

#print axioms Horizon.positive_duration
#print axioms CheckedCall.temporal_scope
#print axioms CheckedCall.static_scope
#print axioms Links.incoming_signal
#print axioms Operator.affine_matrix_exact

end GeoLean.Dynamics.ScientificSchedule

import GeoLean.Dynamics.CoupledExchangeHistory
import GeoLean.Dynamics.ModelRelationLimits

/-! Exact admission boundaries for a scheduled coupled method and a static call. -/
namespace GeoLean.Dynamics.ScientificSchedule

open GeoLean.General (SourceIndex)
open CoupledExchangeHistory (ClockPath StageKey)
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

#print axioms Horizon.positive_duration
#print axioms CheckedCall.temporal_scope
#print axioms CheckedCall.static_scope

end GeoLean.Dynamics.ScientificSchedule

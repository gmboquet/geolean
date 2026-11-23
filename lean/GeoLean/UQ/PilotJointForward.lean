import GeoLean.UQ.ForwardJointExecution

/-! Simultaneous coverage of the registered forward outputs of one pilot
branch under one joint execution law. Different structural models and
priors supply separate interpretations. -/
namespace GeoLean.UQ.PilotJointForward

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.DependentRiskSource
open GeoLean.UQ.ForwardExecution
open GeoLean.UQ.ForwardJointExecution
open MeasureTheory Set

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
  {declared : Declaration}

structure Output (selected : Interpretation (Ω := Ω) declared) where
  packet : ForwardSource.Packet
  roles : Roles
  law : Measure (Input packet)
  input : Ω → Input packet
  trace : Fin 7 → Ω → ℝ
  valid : packet.Valid
  application : Application packet roles selected law input trace

variable {selected : Interpretation (Ω := Ω) declared}

def ExactUses (outputs : Fin n → Output selected) : Prop :=
  declared.uses = (List.ofFn fun index => (outputs index).roles.events).flatten ∧
    (declared.events.map SourceIndex.digest).Nodup

def jointlyEnclosed (outputs : Fin n → Output selected) : Set Ω :=
  ⋂ i, ((outputs i).trace 6) ⁻¹' (certified (outputs i).packet)

theorem jointlyEnclosed_measurable (outputs : Fin n → Output selected) :
    MeasurableSet (jointlyEnclosed outputs) :=
  MeasurableSet.iInter fun index =>
    (outputs index).application.output_measurable measurableSet_Icc

theorem all_outputs_enclosed (outputs : Fin n → Output selected) (exact : ExactUses outputs) :
    (eventUnion selected.event declared.uses)ᶜ ⊆ jointlyEnclosed outputs := by
  intro world success
  refine Set.mem_iInter.mpr fun index => ?_
  have enrolled : ∀ event ∈ (outputs index).roles.events, event ∈ declared.uses := by
    intro event present
    rw [exact.1]
    exact List.mem_flatten.mpr ⟨(outputs index).roles.events,
      List.mem_ofFn.mpr ⟨index, rfl⟩, present⟩
  exact good_execution_enclosed_of_uses (outputs index).valid enrolled selected
    (outputs index).application success

theorem shared_failure_charged_once (outputs : Fin n → Output selected) (exact : ExactUses outputs)
    (valid : declared.Valid) (index : Fin n) {event : SourceIndex} (used : event ∈ (outputs index).roles.events) :
    (declared.events.map SourceIndex.digest).count event.digest = 1 := by
  have enrolled : event ∈ declared.uses := by
    rw [exact.1]
    exact List.mem_flatten.mpr ⟨(outputs index).roles.events, List.mem_ofFn.mpr ⟨index, rfl⟩, used⟩
  exact List.count_eq_one_of_mem exact.2
    (List.mem_map.mpr ⟨event, (declared.charged_once valid).2 event enrolled, rfl⟩)

theorem dependent_pilot_coverage (outputs : Fin n → Output selected) (exact : ExactUses outputs)
    (valid : declared.Valid) :
    (∀ i, selected.law.map (outputs i).input = (outputs i).law) ∧
      1 - (declared.total : ℝ) ≤ selected.law.real (jointlyEnclosed outputs) := by
  letI := selected.probability
  exact ⟨fun i => (outputs i).application.input_marginal,
    (declared.dependent_success valid selected).trans
      (measureReal_mono (all_outputs_enclosed outputs exact))⟩

#print axioms jointlyEnclosed_measurable
#print axioms all_outputs_enclosed
#print axioms shared_failure_charged_once
#print axioms dependent_pilot_coverage

end GeoLean.UQ.PilotJointForward

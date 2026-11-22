import GeoLean.Dynamics.ModelRelationLimits

namespace GeoLean.ModelRelationLimitsFixture

open GeoLean.Dynamics.ModelRelationLimits
open GeoLean.Wire

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private def finiteRequest := include_str "../../fixtures/model_relation_limits/finite-request.json"
private def finitePacket := include_str "../../fixtures/model_relation_limits/finite-packet.json"
private def regulatorFirstRequest := include_str "../../fixtures/model_relation_limits/regulator-first-request.json"
private def regulatorFirstPacket := include_str "../../fixtures/model_relation_limits/regulator-first-packet.json"
private def cutoffFirstRequest := include_str "../../fixtures/model_relation_limits/cutoff-first-request.json"
private def cutoffFirstPacket := include_str "../../fixtures/model_relation_limits/cutoff-first-packet.json"
private def feasibleRequest := include_str "../../fixtures/model_relation_limits/static-feasible-request.json"
private def feasiblePacket := include_str "../../fixtures/model_relation_limits/static-feasible-packet.json"
private def infeasibleRequest := include_str "../../fixtures/model_relation_limits/static-infeasible-request.json"
private def infeasiblePacket := include_str "../../fixtures/model_relation_limits/static-infeasible-packet.json"

private def limits : Limits := {bytes := 2048}
private def raw (source : String) := source.toUTF8.data.toList

private def agrees (requested submitted : String) (mode : Mode) (report : Report) : Bool :=
  match replay (raw requested) (raw submitted) limits with
  | .ok accepted => decide (accepted.requested.mode = mode ∧ accepted.packet.report = report)
  | .error _ => false

#guard agrees finiteRequest finitePacket (.finite (1 / 100) 100) (.evaluation (1 / 2))
#guard agrees regulatorFirstRequest regulatorFirstPacket (.iterated .regulatorThenCutoff) (.limit 0)
#guard agrees cutoffFirstRequest cutoffFirstPacket (.iterated .cutoffThenRegulator) (.limit 1)
#guard agrees feasibleRequest feasiblePacket (.static ⟨1, 0, none⟩) (.constraint (.solution (1 / 2) (1 / 2)))
#guard agrees infeasibleRequest infeasiblePacket (.static ⟨1, 0, some 0⟩) (.constraint .infeasible)

theorem independent_finite_reference : regulated (1 / 100 : ℝ) 100 = 1 / 2 := by
  norm_num [regulated]

theorem ordered_references_differ :
    LimitOrder.regulatorThenCutoff.Holds (0 : ℝ) ∧ LimitOrder.cutoffThenRegulator.Holds (1 : ℝ) ∧
    ¬ ∃ result, LimitOrder.regulatorThenCutoff.Holds result ∧ LimitOrder.cutoffThenRegulator.Holds result := by
  refine ⟨?_, ?_, iterated_limits_do_not_commute⟩
  · exact (LimitOrder.exact .regulatorThenCutoff 0).mpr (by norm_num [LimitOrder.value])
  · exact (LimitOrder.exact .cutoffThenRegulator 1).mpr (by norm_num [LimitOrder.value])

theorem independent_static_references :
    (StaticAnswer.solution (1 / 2) (1 / 2)).Sound ⟨1, 0, none⟩ ∧
      StaticAnswer.infeasible.Sound ⟨1, 0, some 0⟩ := by
  constructor
  · have verified := StaticSystem.answer_sound ⟨1, 0, none⟩
    have report : (StaticSystem.mk 1 0 none).answer = .solution (1 / 2) (1 / 2) := by decide +kernel
    simpa only [report] using verified
  · have verified := StaticSystem.answer_sound ⟨1, 0, some 0⟩
    have report : (StaticSystem.mk 1 0 (some 0)).answer = .infeasible := by decide +kernel
    simpa only [report] using verified

#print axioms independent_finite_reference
#print axioms ordered_references_differ
#print axioms independent_static_references

end GeoLean.ModelRelationLimitsFixture

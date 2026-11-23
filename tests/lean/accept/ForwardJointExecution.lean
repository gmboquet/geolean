import GeoLean.UQ.ForwardJointSource
import GeoLean.Statistics.UniformUnit

namespace GeoLean.ForwardJointFixture

open GeoLean.General (SourceIndex)
open GeoLean.Statistics UniformUnit DependentRiskSource
open GeoLean.UQ ForwardExecution ForwardJointExecution ForwardJointSource
open GeoLean.Wire (Limits)
open Set MeasureTheory
open scoped unitInterval ENNReal

private def raw (text : String) := text.toUTF8.data.toList
private def limits : Limits := {bytes := 65536}

private def forwardSource := raw (include_str "../../fixtures/forward_joint_execution/forward-source.json")
private def forwardRequest := raw (include_str "../../fixtures/forward_joint_execution/forward-request.json")
private def inputOriginal := raw (include_str "../../fixtures/forward_joint_execution/input-law.json")
private def pushOriginal := raw (include_str "../../fixtures/forward_joint_execution/pushforward.json")
private def riskRequest := raw (include_str "../../fixtures/forward_joint_execution/risk-request.json")
private def riskReport := raw (include_str "../../fixtures/forward_joint_execution/risk-result.json")
private def jointRequest := raw (include_str "../../fixtures/forward_joint_execution/joint-request.json")
private def jointReport := raw (include_str "../../fixtures/forward_joint_execution/joint-result.json")

private def sourcePin : SourceIndex := ⟨"sha256:bde123a2bf5edfd33d8c9c90540c2a18dad7c36463612f6cfda98b130d5f7bb4", 1261⟩
private def requestPin : SourceIndex := ⟨"sha256:9e6b1ed7ac6449019cfe75df9962cd7f335340de9e91fb00c768869e54ea08e7", 287⟩
private def inputPin : SourceIndex := ⟨"sha256:9d8048f70b2083873bffbb445bd1ddf6473c4942adff17c371e12425a855c53f", 252⟩
private def pushPin : SourceIndex := ⟨"sha256:3fab3ae475d0bf1d7803a58734d4c99cde71e1d85aa3f3966532058208e79d35", 438⟩
private def riskRequestPin : SourceIndex := ⟨"sha256:7e8beca58226f6e19698ea5f5dacf9f2051ec6b125664a3c2bfef136446f064e", 1571⟩
private def riskReportPin : SourceIndex := ⟨"sha256:7a628ef3e0f1d45ec2899de60a0fa39f68e8f0dbcb101d0a33dd08cf9d50f6a6", 1627⟩
private def candidatePin : SourceIndex := ⟨"sha256:dc2f9c48dbdbd8a949ef2a6b9cee027df0cd15f79146363a8146ceecfcb5cbfb", 125⟩
private def jointPin : SourceIndex := ⟨"sha256:8b3547ba2bcf9efbce0b0589bae5dffa5fba92a45472d5cb570bd54fc7ffb46a", 253⟩
private def leftPin : SourceIndex := ⟨"sha256:c128357e201bbc3f37e770e2543a9eb2f23c5af0f047b503b599a4afe96ecb96", 205⟩
private def rightPin : SourceIndex := ⟨"sha256:fd8ea52ba70f6abac7fe8489d192f51e10faa0957bc8f16909810408dfde5600", 207⟩
private def emptyPin : SourceIndex := ⟨"sha256:2dc52e124a4dd1c8aee853411d8d56c33240c36bbb8afdaa0813e90848b48ead", 204⟩
private def leftWarrant : SourceIndex := ⟨"sha256:3b072634f85e4491b523b25df9870cff2d3c24ddf73884c861237cf5b39e69e7", 319⟩
private def rightWarrant : SourceIndex := ⟨"sha256:ffc6a7bf6e368f41084111a7c46c33efcc030bfd82e4a62c6c843421754fd22b", 335⟩
private def emptyWarrant : SourceIndex := ⟨"sha256:a6e0b3b23c1909cdac8df0a1f5964434e7a73de8cf04e04fd674bb8bfb480f0e", 310⟩

private def pins : Pins := ⟨candidatePin, requestPin, riskRequestPin, riskReportPin⟩

private def channel (name : String) : ForwardSource.Channel :=
  ⟨some (1 / 30), "checked-stage-" ++ name⟩

private def packet : ForwardSource.Packet :=
  ⟨⟨"continuous-nonfinite/v1", inputPin.digest, ["uniform-unit-interval"]⟩,
    ⟨channel "distribution", channel "sampling", channel "discretization",
      channel "solver", channel "surrogate", channel "numerical"⟩,
    ⟨1 / 5, 1 / 10, 3 / 10⟩,
    ⟨⟨0, 1⟩, ⟨1, -3 / 5⟩, ⟨-2 / 5, 2 / 5⟩, ⟨-3 / 5, 3 / 5⟩, pushPin.digest⟩⟩

private def roles : Roles := ⟨leftPin, emptyPin, emptyPin, rightPin, rightPin, emptyPin, rightPin⟩

private def declaration : Declaration :=
  ⟨jointPin, roles.events,
    [⟨leftPin, leftWarrant, 1 / 5⟩, ⟨emptyPin, emptyWarrant, 0⟩, ⟨rightPin, rightWarrant, 1 / 10⟩], 3 / 10⟩

private def projection : Projection := ⟨3 / 10, 7 / 10, ⟨-3 / 5, 3 / 5⟩, ⟨-3 / 5, 3 / 5⟩⟩

private abbrev ForwardOriginal := ForwardSource.OriginalCertificate forwardSource forwardRequest
  inputOriginal pushOriginal limits 256 sourcePin.digest inputPin.digest pushPin.digest

private abbrev RiskOriginal := DependentRiskSource.OriginalCertificate riskRequest riskReport limits

private def acceptsOriginals : Bool :=
  match ForwardSource.replay forwardSource forwardRequest inputOriginal pushOriginal limits 256
      sourcePin.digest inputPin.digest pushPin.digest, DependentRiskSource.replay riskRequest riskReport limits with
  | some forward, .ok risk =>
    match ForwardJointSource.replay jointRequest jointReport pins forward risk with
    | .ok admitted => decide (forward.packet = packet ∧ risk.selected = declaration ∧
        admitted.packet.result = projection ∧ admitted.selected.roles = roles)
    | .error _ => false
  | _, _ => false

#guard acceptsOriginals

private def atMost (x : ℝ) : Set I := {u | (u : ℝ) ≤ x}
private def high : Set I := (atMost (9 / 10))ᶜ

private theorem measurable_atMost (x : ℝ) : MeasurableSet (atMost x) :=
  measurableSet_le measurable_subtype_coe measurable_const

private theorem left_mass : UniformUnit.law.real (atMost (1 / 5)) = 1 / 5 :=
  UniformUnit.threshold_mass _ (by norm_num) (by norm_num)

private theorem right_mass : UniformUnit.law.real high = 1 / 10 := by
  have mass : UniformUnit.law.real (atMost (9 / 10)) = 9 / 10 :=
    UniformUnit.threshold_mass _ (by norm_num) (by norm_num)
  rw [high, measureReal_compl (measurable_atMost _), measureReal_univ_eq_one, mass]
  norm_num

private def badEvent (original : SourceIndex) : Set I :=
  if original = leftPin then atMost (1 / 5) else
    if original = rightPin then high else ∅

private theorem event_measurable (original : SourceIndex) : MeasurableSet (badEvent original) := by
  unfold badEvent
  split_ifs
  · exact measurable_atMost _
  · exact (measurable_atMost _).compl
  · exact MeasurableSet.empty

private theorem left_distinct : rightPin ≠ leftPin := by decide
private theorem empty_not_left : emptyPin ≠ leftPin := by decide
private theorem empty_not_right : emptyPin ≠ rightPin := by decide

private theorem badEvent_left : badEvent leftPin = atMost (1 / 5) := by simp [badEvent]
private theorem badEvent_right : badEvent rightPin = high := by simp [badEvent, left_distinct]
private theorem badEvent_empty : badEvent emptyPin = ∅ := by simp [badEvent, empty_not_left, empty_not_right]

private noncomputable def selectedLaw : Interpretation (Ω := I) declaration where
  lawOriginal := jointPin
  exact_law := rfl
  law := UniformUnit.law
  probability := inferInstance
  event := badEvent
  measurable_events := fun event _ => event_measurable event
  marginals := by
    intro original admitted
    change original ∈ [⟨leftPin, leftWarrant, 1 / 5⟩, ⟨emptyPin, emptyWarrant, 0⟩,
      ⟨rightPin, rightWarrant, 1 / 10⟩] at admitted
    simp only [List.mem_cons, List.not_mem_nil, or_false] at admitted
    rcases admitted with rfl | rfl | rfl
    · refine ⟨?_⟩
      change UniformUnit.law.real (badEvent leftPin) ≤ ((1 / 5 : ℚ) : ℝ)
      rw [badEvent_left, left_mass]
      norm_num
    · refine ⟨?_⟩
      change UniformUnit.law.real (badEvent emptyPin) ≤ ((0 : ℚ) : ℝ)
      simp [badEvent_empty]
    · refine ⟨?_⟩
      change UniformUnit.law.real (badEvent rightPin) ≤ ((1 / 10 : ℚ) : ℝ)
      rw [badEvent_right, right_mass]
      norm_num

private def input (u : I) : Input packet := ⟨u, by
  change ((0 : ℚ) : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ ((1 : ℚ) : ℝ)
  simpa only [Rat.cast_zero, Rat.cast_one] using u.property⟩

private theorem input_measurable : Measurable input := measurable_subtype_coe.subtype_mk

private noncomputable def marginal : Measure (Input packet) := UniformUnit.law.map input

private def jump (stage : Fin 7) : Prop := stage = 3 ∨ stage = 6

private instance (stage : Fin 7) : Decidable (jump stage) := by unfold jump; infer_instance

private noncomputable def stages (stage : Fin 7) (u : I) : ℝ :=
  if jump stage ∧ (9 / 10 : ℝ) < u.val then 2 else u.val - 3 / 5 - (stage.val : ℝ) / 30

private theorem measured_output : Measurable (stages 6) := by
  have exact : stages 6 = fun u : I =>
      if (9 / 10 : ℝ) < (u : ℝ) then 2 else (u : ℝ) - 3 / 5 - (↑(6 : ℕ) : ℝ) / 30 := by
    funext u
    simp [stages, jump]
  rw [exact]
  exact measurable_const.ite (measurableSet_lt measurable_const measurable_subtype_coe)
    ((measurable_subtype_coe.sub_const _).sub_const _)

private theorem reference_failure_covered :
    input ⁻¹' referenceFailure packet ⊆ badEvent leftPin := by
  rw [badEvent_left]
  intro u failure
  change (u : ℝ) ≤ 1 / 5
  by_contra! above
  apply failure
  have unitUpper := u.property.2
  change u.val ≤ (1 : ℝ) at unitUpper
  change reference packet (input u) ∈ computed packet
  norm_num [reference, computed, packet, input]
  exact ⟨by linarith only [above], by linarith only [unitUpper]⟩

private theorem jump_channel_event (i : Fin 6) :
    (jump i.succ ∨ jump i.castSucc) → roles.channel i = rightPin := by
  fin_cases i <;> decide +kernel

private theorem safe_increment (i : Fin 6) (u : I)
    (safe : u ∉ badEvent (roles.channel i)) :
    |stages i.succ u - stages i.castSucc u| ≤ (radius packet.channels i : ℝ) := by
  have before : ¬ (jump i.castSucc ∧ (9 / 10 : ℝ) < u.val) := by
    rintro ⟨spike, after⟩
    apply safe
    rw [jump_channel_event i (.inr spike), badEvent_right]
    exact not_le_of_gt after
  have after : ¬ (jump i.succ ∧ (9 / 10 : ℝ) < u.val) := by
    rintro ⟨spike, after⟩
    apply safe
    rw [jump_channel_event i (.inl spike), badEvent_right]
    exact not_le_of_gt after
  have cap : (radius packet.channels i : ℝ) = 1 / 30 := by
    fin_cases i <;> norm_num [radius, packet, channel]
  rw [cap]
  simp only [stages, before, after, if_false, Fin.val_succ, Fin.coe_castSucc, Nat.cast_add, Nat.cast_one]
  rw [show u.val - 3 / 5 - ((i.val : ℝ) + 1) / 30 - (u.val - 3 / 5 - (i.val : ℝ) / 30) =
    -(1 / 30 : ℝ) by ring]
  norm_num

private theorem application :
    ForwardJointExecution.Application packet roles selectedLaw marginal input stages := by
  refine ⟨input_measurable, rfl, ?_, reference_failure_covered, safe_increment, measured_output⟩
  intro u
  have noJump : ¬ jump 0 := by decide
  norm_num [stages, noJump, reference, packet, input, sub_eq_add_neg]

private theorem realized_region :
    (stages 6) ⁻¹' Icc (-(3 / 5 : ℝ)) (3 / 5) = {u : I | 1 / 5 ≤ u.val ∧ u.val ≤ 9 / 10} := by
  ext u
  change stages 6 u ∈ Icc (-(3 / 5 : ℝ)) (3 / 5) ↔ 1 / 5 ≤ u.val ∧ u.val ≤ 9 / 10
  by_cases failed : (9 / 10 : ℝ) < u.val
  · have above : ¬ u.val ≤ (9 / 10 : ℝ) := not_le_of_gt failed
    norm_num [stages, jump, failed, above]
  · have upper : u.val ≤ (9 / 10 : ℝ) := le_of_not_gt failed
    norm_num [stages, jump, failed, upper]
    intro _
    linarith only [upper]

theorem exact_shared_execution_coverage :
    (UniformUnit.law.map (stages 6)).real (Icc (-(3 / 5 : ℝ)) (3 / 5)) = 7 / 10 := by
  let retained : Set I := {u | 1 / 5 ≤ u.val ∧ u.val ≤ 9 / 10}
  have measurable : MeasurableSet retained :=
    (measurableSet_le measurable_const measurable_subtype_coe).inter
      (measurableSet_le measurable_subtype_coe measurable_const)
  have image : Subtype.val '' retained = Icc (1 / 5 : ℝ) (9 / 10) := by
    ext y
    constructor
    · rintro ⟨u, inside, rfl⟩
      exact inside
    · intro inside
      exact ⟨⟨y, ⟨le_trans (by norm_num) inside.1, inside.2.trans (by norm_num)⟩⟩, inside, rfl⟩
  rw [map_measureReal_apply measured_output measurableSet_Icc, realized_region]
  change (UniformUnit.law retained).toReal = 7 / 10
  rw [UniformUnit.law, Measure.comap_apply _ Subtype.val_injective
    (fun _ hs => measurableSet_Icc.subtype_image hs) _ measurable, image, Real.volume_Icc]
  norm_num

theorem independent_product_overstates_shared_coverage :
    (UniformUnit.law.map (stages 6)).real (Icc (-(3 / 5 : ℝ)) (3 / 5)) <
      (1 - 1 / 5) * (1 - 1 / 10) := by
  rw [exact_shared_execution_coverage]
  norm_num

theorem three_numeric_uses_charge_one_source :
    declaration.uses.count rightPin = 3 ∧ (declaration.events.map SourceIndex.digest).count rightPin.digest = 1 := by
  refine ⟨by decide +kernel, ?_⟩
  exact Roles.charged_only_once (roles := roles) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem original_joint_lower_bound {forward : ForwardOriginal} {risk : RiskOriginal}
    (checked : ForwardJointSource.Certificate jointRequest jointReport pins forward risk)
    (sameForward : forward.packet = packet) (sameRisk : risk.selected = declaration)
    (sameRoles : checked.selected.roles = roles) (sameProjection : checked.packet.result = projection) :
    (7 / 10 : ℝ) ≤ (UniformUnit.law.map (stages 6)).real (Icc (-(3 / 5 : ℝ)) (3 / 5)) := by
  have existsJoint :
      ∃ (law : Interpretation (Ω := I) risk.selected) (μ : Measure (Input forward.packet))
        (originalInput : I → Input forward.packet),
        law.law = UniformUnit.law ∧
          ForwardJointExecution.Application forward.packet checked.selected.roles law μ originalInput stages := by
    rw [sameForward, sameRisk, sameRoles]
    exact ⟨selectedLaw, marginal, input, rfl, application⟩
  obtain ⟨law, μ, originalInput, sameLaw, paired⟩ := existsJoint
  have bound := (checked.requested_output_coverage law paired).2.2.2
  rw [sameProjection, sameLaw] at bound
  norm_num [projection] at bound ⊢
  exact bound

#print axioms exact_shared_execution_coverage
#print axioms independent_product_overstates_shared_coverage
#print axioms three_numeric_uses_charge_one_source
#print axioms original_joint_lower_bound

end GeoLean.ForwardJointFixture

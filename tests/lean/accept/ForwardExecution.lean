import GeoLean.UQ.ForwardExecution
import GeoLean.Statistics.UniformUnit

namespace ForwardExecutionFixture

open GeoLean.UQ.ForwardSource GeoLean.UQ.ForwardExecution
open GeoLean.Statistics Set MeasureTheory
open scoped unitInterval ENNReal
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private def bytes (text : String) : List UInt8 := text.toUTF8.data.toList

private def lawPin := "sha256:9d8048f70b2083873bffbb445bd1ddf6473c4942adff17c371e12425a855c53f"
private def pushPin := "sha256:3fab3ae475d0bf1d7803a58734d4c99cde71e1d85aa3f3966532058208e79d35"
private def sourcePin := "sha256:bde123a2bf5edfd33d8c9c90540c2a18dad7c36463612f6cfda98b130d5f7bb4"
private def lawBytes := bytes r#"{"assumptions":["same-joint-law"],"format":"scicert-uq-source-artifact/0.2","kind":"input-law/v2","origin":"synthetic-fixture","projection":{"family":"continuous-nonfinite/v1","model_premises":["uniform-unit-interval"]},"qualification":"NOT_QUALIFIED"}"#
private def pushBytes := bytes r#"{"assumptions":["same-joint-law"],"format":"scicert-uq-source-artifact/0.2","kind":"pushforward/v2","origin":"synthetic-fixture","projection":{"computed_enclosure":{"lower":"-2/5","upper":"2/5"},"domain":{"kind":"compact-real-interval/v1","lower":"0/1","upper":"1/1"},"exact_output":{"intercept":"-3/5","slope":"1/1"},"law_digest":"sha256:9d8048f70b2083873bffbb445bd1ddf6473c4942adff17c371e12425a855c53f"},"qualification":"NOT_QUALIFIED"}"#
private def sourceText := r#"{"channels":{"discretization":{"basis":"checked-stage-discretization","bound":"1/30"},"distribution":{"basis":"checked-stage-distribution","bound":"1/30"},"numerical":{"basis":"checked-stage-numerical","bound":"1/30"},"sampling":{"basis":"checked-stage-sampling","bound":"1/30"},"solver":{"basis":"checked-stage-solver","bound":"1/30"},"surrogate":{"basis":"checked-stage-surrogate","bound":"1/30"}},"confidence":{"numerical_failure_risk":"1/10","statistical_risk":"1/5","total_risk":"3/10"},"format":"scicert-uq-certificate/0.1","law":{"family":"continuous-nonfinite/v1","model_premises":["uniform-unit-interval"],"source_digest":"sha256:9d8048f70b2083873bffbb445bd1ddf6473c4942adff17c371e12425a855c53f"},"mode":"forward/v2","profile":{"certified_enclosure":{"lower":"-3/5","upper":"3/5"},"computed_enclosure":{"lower":"-2/5","upper":"2/5"},"domain":{"kind":"compact-real-interval/v1","lower":"0/1","upper":"1/1"},"exact_output":{"intercept":"-3/5","slope":"1/1"},"kind":"enclosure","proof":{"module":"GeoLean.UQ.Transport","source_digest":"sha256:0a766c4520cf1815c72350056e6b2264c108d1b9b358591dad02836141d8284a","theorem":"forward_affine_pushforward_enclosure"},"pushforward_digest":"sha256:3fab3ae475d0bf1d7803a58734d4c99cde71e1d85aa3f3966532058208e79d35"}}"#
private def requestText := r#"{"end_to_end_upper":"3/5","format":"scicert-uq-request/0.2","mode":"forward/v2","required_channels":["discretization","distribution","numerical","sampling","solver","surrogate"],"source":"sha256:bde123a2bf5edfd33d8c9c90540c2a18dad7c36463612f6cfda98b130d5f7bb4","total_risk_upper":"3/10"}"#
private def source := bytes sourceText
private def request := bytes requestText

private def selected := replay source request lawBytes pushBytes {} 256 sourcePin lawPin pushPin

private def channel (name : String) : Channel := ⟨some (1 / 30), "checked-stage-" ++ name⟩

private def packet : Packet :=
  ⟨⟨"continuous-nonfinite/v1", lawPin, ["uniform-unit-interval"]⟩,
    ⟨channel "distribution", channel "sampling", channel "discretization",
      channel "solver", channel "surrogate", channel "numerical"⟩,
    ⟨1 / 5, 1 / 10, 3 / 10⟩,
    ⟨⟨0, 1⟩, ⟨1, -3 / 5⟩, ⟨-2 / 5, 2 / 5⟩, ⟨-3 / 5, 3 / 5⟩, pushPin⟩⟩

private def claim : Request := ⟨sourcePin, 3 / 5, 3 / 10⟩

theorem originals_replayed : selected.map (fun c => (c.packet, c.claim)) = some (packet, claim) := by
  decide +kernel

theorem stale_source_refused :
    (replay source request lawBytes pushBytes {} 256 lawPin lawPin pushPin).isNone = true := by
  decide +kernel

private def tighterRequest := bytes r#"{"end_to_end_upper":"3/5","format":"scicert-uq-request/0.2","mode":"forward/v2","required_channels":["discretization","distribution","numerical","sampling","solver","surrogate"],"source":"sha256:bde123a2bf5edfd33d8c9c90540c2a18dad7c36463612f6cfda98b130d5f7bb4","total_risk_upper":"7/25"}"#

theorem tighter_risk_request_refused :
    (replay source tighterRequest lawBytes pushBytes
      {} 256 sourcePin lawPin pushPin).isNone = true := by
  decide +kernel

private def changedPin := "sha256:7ed62a1428debafddf8a4fc24f534240ef568a038d7e0c1fcad8b0a7f50b5b6a"
private def changedSource := bytes r#"{"channels":{"discretization":{"basis":"checked-stage-discretization","bound":"1/30"},"distribution":{"basis":"checked-stage-distribution","bound":"1/30"},"numerical":{"basis":"checked-stage-numerical","bound":"1/30"},"sampling":{"basis":"checked-stage-sampling","bound":"1/30"},"solver":{"basis":"checked-stage-solver","bound":"1/30"},"surrogate":{"basis":"checked-stage-surrogate","bound":"1/30"}},"confidence":{"numerical_failure_risk":"1/10","statistical_risk":"1/5","total_risk":"3/10"},"format":"scicert-uq-certificate/0.1","law":{"family":"continuous-nonfinite/v1","model_premises":["uniform-unit-interval"],"source_digest":"sha256:9d8048f70b2083873bffbb445bd1ddf6473c4942adff17c371e12425a855c53f"},"mode":"forward/v2","profile":{"certified_enclosure":{"lower":"-17/30","upper":"3/5"},"computed_enclosure":{"lower":"-2/5","upper":"2/5"},"domain":{"kind":"compact-real-interval/v1","lower":"0/1","upper":"1/1"},"exact_output":{"intercept":"-3/5","slope":"1/1"},"kind":"enclosure","proof":{"module":"GeoLean.UQ.Transport","source_digest":"sha256:0a766c4520cf1815c72350056e6b2264c108d1b9b358591dad02836141d8284a","theorem":"forward_affine_pushforward_enclosure"},"pushforward_digest":"sha256:3fab3ae475d0bf1d7803a58734d4c99cde71e1d85aa3f3966532058208e79d35"}}"#
private def changedRequest := bytes r#"{"end_to_end_upper":"3/5","format":"scicert-uq-request/0.2","mode":"forward/v2","required_channels":["discretization","distribution","numerical","sampling","solver","surrogate"],"source":"sha256:7ed62a1428debafddf8a4fc24f534240ef568a038d7e0c1fcad8b0a7f50b5b6a","total_risk_upper":"3/10"}"#

theorem omitted_error_expansion_refused :
    (replay changedSource changedRequest lawBytes pushBytes
      {} 256 changedPin lawPin pushPin).isNone = true := by
  decide +kernel

private def sourceInput (u : I) : Input packet := ⟨u, by
  change ((0 : ℚ) : ℝ) ≤ u.val ∧ u.val ≤ ((1 : ℚ) : ℝ)
  simpa only [Rat.cast_zero, Rat.cast_one] using u.property⟩

private theorem sourceInput_measurable : Measurable sourceInput :=
  measurable_subtype_coe.subtype_mk

private noncomputable def declaredLaw : Measure (Input packet) :=
  UniformUnit.law.map sourceInput

private def bad : Set I := {u | (9 / 10 : ℝ) < u.val}

private noncomputable def stages (i : Fin 7) (u : I) : ℝ :=
  if i = 6 ∧ (9 / 10 : ℝ) < u.val then 2 else u.val - 3 / 5 - (i.val : ℝ) / 30

private theorem reported_measurable : Measurable (stages 6) := by
  have same : stages 6 = fun u : I =>
      if (9 / 10 : ℝ) < u.val then 2 else u.val - 3 / 5 - (↑(6 : ℕ) : ℝ) / 30 := by
    funext u
    simp [stages]
  rw [same]
  exact measurable_const.ite (measurableSet_lt measurable_const measurable_subtype_coe)
    ((measurable_subtype_coe.sub_const _).sub_const _)

private theorem numerical_failure_mass : UniformUnit.law.real bad = 1 / 10 := by
  let accepted : Set I := {u | u.val ≤ (9 / 10 : ℝ)}
  have measurable : MeasurableSet accepted := measurableSet_le measurable_subtype_coe measurable_const
  have same : bad = acceptedᶜ := by ext u; simp [bad, accepted, not_le]
  have mass : UniformUnit.law.real accepted = 9 / 10 :=
    UniformUnit.threshold_mass _ (by norm_num) (by norm_num)
  rw [same, measureReal_compl measurable, measureReal_univ_eq_one, mass]
  norm_num

private theorem application : Application packet UniformUnit.law declaredLaw sourceInput stages bad := by
  refine ⟨sourceInput_measurable, rfl, ?_, ?_, ?_, ?_, reported_measurable⟩
  · intro u
    have distinct : (0 : Fin 7) ≠ 6 := by decide
    norm_num [stages, distinct, reference, packet, sourceInput, sub_eq_add_neg]
  · have inclusion : sourceInput ⁻¹' referenceFailure packet ⊆ {u : I | u.val ≤ (1 / 5 : ℝ)} := by
      intro u outside
      change u.val ≤ (1 / 5 : ℝ)
      by_contra! above
      apply outside
      have upper := u.property.2
      change u.val ≤ (1 : ℝ) at upper
      change reference packet (sourceInput u) ∈ computed packet
      norm_num [reference, computed, packet, sourceInput]
      exact ⟨by linarith only [above], by linarith only [upper]⟩
    refine ⟨?_⟩
    rw [declaredLaw, map_measureReal_apply sourceInput_measurable (referenceFailure_measurable packet)]
    refine (measureReal_mono inclusion).trans ?_
    rw [UniformUnit.threshold_mass (1 / 5) (by norm_num) (by norm_num)]
    norm_num [packet]
  · refine ⟨?_⟩
    norm_num [packet, numerical_failure_mass]
  · intro u safe i
    have threshold : ¬ (9 / 10 : ℝ) < u.val := safe
    have cap : (radius packet.channels i : ℝ) = 1 / 30 := by
      fin_cases i <;> norm_num [radius, packet, channel]
    rw [cap]
    simp only [stages, threshold, and_false, if_false, Fin.val_succ, Fin.coe_castSucc, Nat.cast_add,
      Nat.cast_one]
    rw [show u.val - 3 / 5 - ((i.val : ℝ) + 1) / 30 - (u.val - 3 / 5 - (i.val : ℝ) / 30) =
      -(1 / 30 : ℝ) by ring]
    norm_num

private theorem realized_region :
    (stages 6) ⁻¹' Icc (-(3 / 5 : ℝ)) (3 / 5) = {u : I | 1 / 5 ≤ u.val ∧ u.val ≤ 9 / 10} := by
  ext u
  change stages 6 u ∈ Icc (-(3 / 5 : ℝ)) (3 / 5) ↔ 1 / 5 ≤ u.val ∧ u.val ≤ 9 / 10
  by_cases failed : (9 / 10 : ℝ) < u.val
  · have above : ¬ u.val ≤ (9 / 10 : ℝ) := not_le_of_gt failed
    norm_num [stages, failed, above]
  · have upper : u.val ≤ (9 / 10 : ℝ) := le_of_not_gt failed
    norm_num [stages, failed, upper]
    intro _
    linarith only [upper]

theorem exact_continuous_coverage :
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
  rw [map_measureReal_apply reported_measurable measurableSet_Icc, realized_region]
  change (UniformUnit.law retained).toReal = 7 / 10
  rw [UniformUnit.law, Measure.comap_apply _ Subtype.val_injective
    (fun _ hs => measurableSet_Icc.subtype_image hs) _ measurable,
    image, Real.volume_Icc]
  norm_num

theorem requested_continuous_coverage :
    Meaning source request lawBytes pushBytes {} 256 sourcePin lawPin pushPin ∧
    (7 / 10 : ℝ) ≤ (UniformUnit.law.map (stages 6)).real (Icc (-(3 / 5 : ℝ)) (3 / 5)) := by
  obtain ⟨c, _, matched⟩ := Option.map_eq_some_iff.mp originals_replayed
  have p : c.packet = packet := congrArg Prod.fst matched
  have r : c.claim = claim := congrArg Prod.snd matched
  have applies : ∃ law input, Application c.packet UniformUnit.law law input stages bad := by
    rw [p]
    exact ⟨declaredLaw, sourceInput, application⟩
  obtain ⟨law, input, checked⟩ := applies
  have verified := original_execution_coverage c UniformUnit.law checked
  refine ⟨verified.1, ?_⟩
  have bound := verified.2
  rw [r] at bound
  norm_num [claim] at bound ⊢
  exact bound

theorem requested_continuous_failure_bound :
    Meaning source request lawBytes pushBytes {} 256 sourcePin lawPin pushPin ∧
    UniformUnit.law.real ((stages 6) ⁻¹' (Icc (-(3 / 5 : ℝ)) (3 / 5))ᶜ) ≤ 3 / 10 := by
  obtain ⟨certificate, _, matched⟩ := Option.map_eq_some_iff.mp originals_replayed
  have packet_matches : certificate.packet = packet := congrArg Prod.fst matched
  have claim_matches : certificate.claim = claim := congrArg Prod.snd matched
  have applies : ∃ law input, Application certificate.packet UniformUnit.law law input stages bad := by
    rw [packet_matches]
    exact ⟨declaredLaw, sourceInput, application⟩
  obtain ⟨law, input, checked⟩ := applies
  obtain ⟨meaning, risk⟩ := original_execution_failure_bound certificate UniformUnit.law checked
  have bound := risk.bound
  rw [claim_matches] at bound
  exact ⟨meaning, by simpa only [claim, Rat.cast_div, Rat.cast_ofNat] using bound⟩

theorem product_coverage_overstates_the_result :
    (UniformUnit.law.map (stages 6)).real (Icc (-(3 / 5 : ℝ)) (3 / 5)) <
    (1 - 1 / 5) * (1 - 1 / 10) := by
  rw [exact_continuous_coverage]
  norm_num

#print axioms originals_replayed
#print axioms stale_source_refused
#print axioms tighter_risk_request_refused
#print axioms omitted_error_expansion_refused
#print axioms exact_continuous_coverage
#print axioms requested_continuous_coverage
#print axioms requested_continuous_failure_bound
#print axioms product_coverage_overstates_the_result

end ForwardExecutionFixture

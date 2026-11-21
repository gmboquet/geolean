import GeoLean.UQ.PosteriorSource
import GeoLean.UQ.RobustSource
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace ContinuousUQFixture

open MeasureTheory Set GeoLean.UQ
open scoped ENNReal
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

private def bytes (text : String) : List UInt8 := text.toUTF8.data.toList

private def posteriorSourcePin := "sha256:8fb5458f158edff8ccedc2931fda384a9b9f3a95e48e1e5bbb943ef5663f17b9"
private def posteriorLawPin := "sha256:cb86cb0b9ce6f865f6f4dfa07495af604d04f66172e586fbec24dd3c93dcd91c"
private def likelihoodPin := "sha256:b6aa3a0c4bf7e801b874003fcf336b63a5ce40aa9bbe52ca8d74542e2a722d90"
private def posteriorSource := bytes r#"{"channels":{"discretization":{"basis":"fixture-exact-error","bound":"0/1"},"distribution":{"basis":"fixture-exact-error","bound":"0/1"},"numerical":{"basis":"fixture-exact-error","bound":"1/200"},"sampling":{"basis":"fixture-exact-error","bound":"0/1"},"solver":{"basis":"fixture-exact-error","bound":"1/200"},"surrogate":{"basis":"fixture-exact-error","bound":"0/1"}},"confidence":{"numerical_failure_risk":"0/1","statistical_risk":"0/1","total_risk":"0/1"},"format":"scicert-uq-certificate/0.1","law":{"family":"continuous-nonfinite/v1","model_premises":["uniform-unit-prior"],"source_digest":"sha256:cb86cb0b9ce6f865f6f4dfa07495af604d04f66172e586fbec24dd3c93dcd91c"},"mode":"continuous-posterior/v2","profile":{"approximate_normalizer":"1/1","approximate_unnormalized_expectation":"1/2","approximation_error":"1/100","domain":{"kind":"compact-real-interval/v1","lower":"0/1","upper":"1/1"},"end_to_end_bound":"3/25","exact_normalizer":"21/20","exact_unnormalized_expectation":"8/15","likelihood_digest":"sha256:b6aa3a0c4bf7e801b874003fcf336b63a5ce40aa9bbe52ca8d74542e2a722d90","likelihood_error":"1/20","normalizer_lower":"1/1","prior_digest":"sha256:cb86cb0b9ce6f865f6f4dfa07495af604d04f66172e586fbec24dd3c93dcd91c","proof":{"module":"GeoLean.UQ.Transport","source_digest":"sha256:0a766c4520cf1815c72350056e6b2264c108d1b9b358591dad02836141d8284a","theorem":"posterior_expectation_transport_with_errors"},"sampler_diagnostics":{"ess":999},"test_bound":"1/1"}}"#
private def posteriorRequest := bytes r#"{"end_to_end_upper":"3/25","format":"scicert-uq-request/0.2","mode":"continuous-posterior/v2","required_channels":["discretization","distribution","numerical","sampling","solver","surrogate"],"source":"sha256:8fb5458f158edff8ccedc2931fda384a9b9f3a95e48e1e5bbb943ef5663f17b9","total_risk_upper":"0/1"}"#
private def posteriorLaw := bytes r#"{"assumptions":["uniform-unit-prior"],"format":"scicert-uq-source-artifact/0.2","kind":"input-law/v2","origin":"synthetic-fixture","projection":{"family":"continuous-nonfinite/v1","model_premises":["uniform-unit-prior"]},"qualification":"NOT_QUALIFIED"}"#
private def likelihood := bytes r#"{"assumptions":["uniform-affine-integral-reference"],"format":"scicert-uq-source-artifact/0.2","kind":"likelihood/v2","origin":"synthetic-fixture","projection":{"approximate_normalizer":"1/1","approximate_unnormalized_expectation":"1/2","domain":{"kind":"compact-real-interval/v1","lower":"0/1","upper":"1/1"},"exact_normalizer":"21/20","exact_unnormalized_expectation":"8/15","prior_digest":"sha256:cb86cb0b9ce6f865f6f4dfa07495af604d04f66172e586fbec24dd3c93dcd91c"},"qualification":"NOT_QUALIFIED"}"#
private def zeroSource := bytes r#"{"channels":{"discretization":{"basis":"fixture-exact-error","bound":"0/1"},"distribution":{"basis":"fixture-exact-error","bound":"0/1"},"numerical":{"basis":"fixture-exact-error","bound":"1/200"},"sampling":{"basis":"fixture-exact-error","bound":"0/1"},"solver":{"basis":"fixture-exact-error","bound":"1/200"},"surrogate":{"basis":"fixture-exact-error","bound":"0/1"}},"confidence":{"numerical_failure_risk":"0/1","statistical_risk":"0/1","total_risk":"0/1"},"format":"scicert-uq-certificate/0.1","law":{"family":"continuous-nonfinite/v1","model_premises":["uniform-unit-prior"],"source_digest":"sha256:cb86cb0b9ce6f865f6f4dfa07495af604d04f66172e586fbec24dd3c93dcd91c"},"mode":"continuous-posterior/v2","profile":{"approximate_normalizer":"1/1","approximate_unnormalized_expectation":"1/2","approximation_error":"1/100","domain":{"kind":"compact-real-interval/v1","lower":"0/1","upper":"1/1"},"end_to_end_bound":"3/25","exact_normalizer":"21/20","exact_unnormalized_expectation":"8/15","likelihood_digest":"sha256:b6aa3a0c4bf7e801b874003fcf336b63a5ce40aa9bbe52ca8d74542e2a722d90","likelihood_error":"1/20","normalizer_lower":"0/1","prior_digest":"sha256:cb86cb0b9ce6f865f6f4dfa07495af604d04f66172e586fbec24dd3c93dcd91c","proof":{"module":"GeoLean.UQ.Transport","source_digest":"sha256:0a766c4520cf1815c72350056e6b2264c108d1b9b358591dad02836141d8284a","theorem":"posterior_expectation_transport_with_errors"},"sampler_diagnostics":{"ess":999},"test_bound":"1/1"}}"#
private def zeroRequest := bytes r#"{"end_to_end_upper":"3/25","format":"scicert-uq-request/0.2","mode":"continuous-posterior/v2","required_channels":["discretization","distribution","numerical","sampling","solver","surrogate"],"source":"sha256:66603ac9ee9685701522eef0c61d3626d53723558607fef649ea27c754148054","total_risk_upper":"0/1"}"#

private def robustSourcePin := "sha256:2a54b394c53de53621e319f114bb497c3f9ae6c7d19e13569884d9ecaec73326"
private def robustLawPin := "sha256:83bee42f404191727693c4aed6678050d5808bfd0163c7d954622d33c1bc533f"
private def dualPin := "sha256:b5339e73be60e7c29bb2bf1bf8b842790e72b19bfed95ec00b9d604b525f8c6b"
private def robustSource := bytes r#"{"channels":{"discretization":{"basis":"fixture-exact-error","bound":"0/1"},"distribution":{"basis":"fixture-exact-error","bound":"0/1"},"numerical":{"basis":"fixture-exact-error","bound":"1/200"},"sampling":{"basis":"fixture-exact-error","bound":"0/1"},"solver":{"basis":"fixture-exact-error","bound":"1/200"},"surrogate":{"basis":"fixture-exact-error","bound":"0/1"}},"confidence":{"numerical_failure_risk":"0/1","statistical_risk":"0/1","total_risk":"0/1"},"format":"scicert-uq-certificate/0.1","law":{"family":"general-nonfinite/v1","model_premises":["unit-support","first-moment-one-half"],"source_digest":"sha256:83bee42f404191727693c4aed6678050d5808bfd0163c7d954622d33c1bc533f"},"mode":"robust-global-dual/v2","profile":{"domain":{"kind":"compact-real-interval/v1","lower":"0/1","upper":"1/1"},"dual":{"intercept":"1/4","slope":"-1/2"},"dual_bound":"0/1","dual_witness_digest":"sha256:b5339e73be60e7c29bb2bf1bf8b842790e72b19bfed95ec00b9d604b525f8c6b","duality_gap":"0/1","end_to_end_upper":"1/100","feasible_value":"0/1","moment":["0/1","1/1"],"moment_target":"1/2","objective":["0/1","1/2","-1/1"],"primal_point":"1/2","proof":{"module":"GeoLean.UQ.Transport","source_digest":"sha256:0a766c4520cf1815c72350056e6b2264c108d1b9b358591dad02836141d8284a","theorem":"global_affine_dual_upper"},"scope":"global"}}"#
private def robustRequest := bytes r#"{"end_to_end_upper":"1/100","format":"scicert-uq-request/0.2","mode":"robust-global-dual/v2","required_channels":["discretization","distribution","numerical","sampling","solver","surrogate"],"source":"sha256:2a54b394c53de53621e319f114bb497c3f9ae6c7d19e13569884d9ecaec73326","total_risk_upper":"0/1"}"#
private def robustLaw := bytes r#"{"assumptions":["unit-support"],"format":"scicert-uq-source-artifact/0.2","kind":"input-law/v2","origin":"synthetic-fixture","projection":{"family":"general-nonfinite/v1","model_premises":["unit-support","first-moment-one-half"]},"qualification":"NOT_QUALIFIED"}"#
private def dual := bytes r#"{"assumptions":["global-quadratic-residual-reference"],"format":"scicert-uq-source-artifact/0.2","kind":"dual-witness/v2","origin":"synthetic-fixture","projection":{"domain":{"kind":"compact-real-interval/v1","lower":"0/1","upper":"1/1"},"dual":{"intercept":"1/4","slope":"-1/2"},"law_digest":"sha256:83bee42f404191727693c4aed6678050d5808bfd0163c7d954622d33c1bc533f","moment":["0/1","1/1"],"objective":["0/1","1/2","-1/1"]},"qualification":"NOT_QUALIFIED"}"#
private def endpointSource := bytes r#"{"channels":{"discretization":{"basis":"fixture-exact-error","bound":"0/1"},"distribution":{"basis":"fixture-exact-error","bound":"0/1"},"numerical":{"basis":"fixture-exact-error","bound":"1/200"},"sampling":{"basis":"fixture-exact-error","bound":"0/1"},"solver":{"basis":"fixture-exact-error","bound":"1/200"},"surrogate":{"basis":"fixture-exact-error","bound":"0/1"}},"confidence":{"numerical_failure_risk":"0/1","statistical_risk":"0/1","total_risk":"0/1"},"format":"scicert-uq-certificate/0.1","law":{"family":"general-nonfinite/v1","model_premises":["unit-support","first-moment-one-half"],"source_digest":"sha256:83bee42f404191727693c4aed6678050d5808bfd0163c7d954622d33c1bc533f"},"mode":"robust-global-dual/v2","profile":{"domain":{"kind":"compact-real-interval/v1","lower":"0/1","upper":"1/1"},"dual":{"intercept":"0/1","slope":"0/1"},"dual_bound":"0/1","dual_witness_digest":"sha256:0441169d3cabf3cbdc2036afb58e6dda95c4f1aa3ee8f88c6ff07c41e077ccaa","duality_gap":"0/1","end_to_end_upper":"1/100","feasible_value":"0/1","moment":["0/1","1/1"],"moment_target":"1/2","objective":["0/1","1/2","-1/1"],"primal_point":"1/2","proof":{"module":"GeoLean.UQ.Transport","source_digest":"sha256:0a766c4520cf1815c72350056e6b2264c108d1b9b358591dad02836141d8284a","theorem":"global_affine_dual_upper"},"scope":"global"}}"#
private def endpointRequest := bytes r#"{"end_to_end_upper":"1/100","format":"scicert-uq-request/0.2","mode":"robust-global-dual/v2","required_channels":["discretization","distribution","numerical","sampling","solver","surrogate"],"source":"sha256:ffef4287f6fc6c6be98409878a8ad14e34de2c9275e6c0c071d850a130403945","total_risk_upper":"0/1"}"#
private def endpointDual := bytes r#"{"assumptions":["global-quadratic-residual-reference"],"format":"scicert-uq-source-artifact/0.2","kind":"dual-witness/v2","origin":"synthetic-fixture","projection":{"domain":{"kind":"compact-real-interval/v1","lower":"0/1","upper":"1/1"},"dual":{"intercept":"0/1","slope":"0/1"},"law_digest":"sha256:83bee42f404191727693c4aed6678050d5808bfd0163c7d954622d33c1bc533f","moment":["0/1","1/1"],"objective":["0/1","1/2","-1/1"]},"qualification":"NOT_QUALIFIED"}"#

private def channel (bound : ℚ) : ForwardSource.Channel := ⟨some bound, "fixture-exact-error"⟩
private def channels : ForwardSource.Channels :=
  ⟨channel 0, channel 0, channel 0, channel (1 / 200), channel 0, channel (1 / 200)⟩
private def priorDomain : ForwardSource.Interval := ⟨0, 1⟩

private def posteriorPacket : PosteriorSource.Packet :=
  ⟨⟨"continuous-nonfinite/v1", posteriorLawPin, ["uniform-unit-prior"]⟩, channels, ⟨0, 0, 0⟩,
    ⟨priorDomain, posteriorLawPin, likelihoodPin, 21 / 20, 1, 1, 1 / 20, 1,
      8 / 15, 1 / 2, 1 / 100, 3 / 25⟩⟩
private def posteriorClaim : PosteriorSource.Request := ⟨posteriorSourcePin, 3 / 25, 0⟩
private def posteriorSelected :=
  PosteriorSource.replay posteriorSource posteriorRequest posteriorLaw likelihood {} 256
    posteriorSourcePin posteriorLawPin likelihoodPin

private def robustPacket : RobustSource.Packet :=
  ⟨⟨"general-nonfinite/v1", robustLawPin, ["unit-support", "first-moment-one-half"]⟩,
    channels, ⟨0, 0, 0⟩, ⟨priorDomain, ⟨0, 1 / 2, -1⟩, ⟨1, 0⟩, ⟨-1 / 2, 1 / 4⟩,
      1 / 2, 1 / 2, 0, 0, 0, 1 / 100, dualPin⟩⟩
private def robustClaim : RobustSource.Request := ⟨robustSourcePin, 1 / 100, 0⟩
private def robustSelected :=
  RobustSource.replay robustSource robustRequest robustLaw dual {} 256
    robustSourcePin robustLawPin dualPin

theorem posterior_originals_replayed :
    posteriorSelected.map (fun c => (c.packet, c.claim)) = some (posteriorPacket, posteriorClaim) := by
  decide +kernel

theorem zero_normalizer_lower_bound_refused :
    (PosteriorSource.replay zeroSource zeroRequest posteriorLaw likelihood {} 256
      "sha256:66603ac9ee9685701522eef0c61d3626d53723558607fef649ea27c754148054" posteriorLawPin likelihoodPin).isNone = true := by
  decide +kernel

theorem stale_likelihood_refused :
    (PosteriorSource.replay posteriorSource posteriorRequest posteriorLaw likelihood {} 256
      posteriorSourcePin posteriorLawPin posteriorLawPin).isNone = true := by
  decide +kernel

theorem robust_originals_replayed :
    robustSelected.map (fun c => (c.packet, c.claim)) = some (robustPacket, robustClaim) := by
  decide +kernel

theorem endpoint_only_dual_refused :
    (RobustSource.replay endpointSource endpointRequest robustLaw endpointDual {} 256
      "sha256:ffef4287f6fc6c6be98409878a8ad14e34de2c9275e6c0c071d850a130403945" robustLawPin "sha256:0441169d3cabf3cbdc2036afb58e6dda95c4f1aa3ee8f88c6ff07c41e077ccaa").isNone = true := by
  decide +kernel

theorem endpoint_residual_has_interior_dip :
    let residual : RobustSource.Quadratic := ⟨0, -1 / 2, 1⟩
    0 ≤ residual.eval 0 ∧ 0 ≤ residual.eval 1 ∧ residual.eval (1 / 4) < 0 := by
  norm_num [RobustSource.Quadratic.eval]

private abbrev UnitDomain := Icc ((0 : ℚ) : ℝ) ((1 : ℚ) : ℝ)
private noncomputable def unitLaw : Measure UnitDomain := (volume : Measure ℝ).comap Subtype.val

private instance unit_probability : IsProbabilityMeasure unitLaw where
  measure_univ := by
    have image : Subtype.val '' (Set.univ : Set UnitDomain) =
        Icc ((0 : ℚ) : ℝ) ((1 : ℚ) : ℝ) := by ext x; simp
    rw [unitLaw, Measure.comap_apply _ Subtype.val_injective
      (fun _ hs => measurableSet_Icc.subtype_image hs) _ MeasurableSet.univ,
      image, Real.volume_Icc]
    norm_num

private instance : NoAtoms unitLaw where
  measure_singleton point := by
    rw [unitLaw, Measure.comap_apply _ Subtype.val_injective
      (fun _ hs => measurableSet_Icc.subtype_image hs) _ (measurableSet_singleton point)]
    simp

private theorem unit_integral (f : ℝ → ℝ) :
    (∫ x : UnitDomain, f x.val ∂unitLaw) = ∫ x in (0 : ℝ)..1, f x := by
  rw [unitLaw, integral_subtype_comap measurableSet_Icc f]
  simp only [Rat.cast_zero, Rat.cast_one]
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]

private theorem unit_integrable {f : ℝ → ℝ} (continuous : Continuous f) :
    Integrable (fun x : UnitDomain => f x.val) unitLaw :=
  (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp continuous.continuousOn.integrableOn_Icc

private theorem first_moment : (∫ x : UnitDomain, x.val ∂unitLaw) = 1 / 2 := by
  rw [unit_integral (fun x => x), integral_id]
  norm_num

private theorem second_moment : (∫ x : UnitDomain, x.val ^ 2 ∂unitLaw) = 1 / 3 := by
  rw [unit_integral (fun x => x ^ 2), integral_pow]
  norm_num

private noncomputable def exactLikelihood (x : UnitDomain) : ℝ := 1 + x.val / 10

private theorem likelihood_integrable : Integrable exactLikelihood unitLaw :=
  unit_integrable (f := fun x => 1 + x / 10) (by fun_prop)

private theorem likelihood_nonnegative : 0 ≤ᵐ[unitLaw] exactLikelihood :=
  Filter.Eventually.of_forall fun x => by
    have positive : (0 : ℝ) ≤ x.val := by simpa only [Rat.cast_zero] using x.property.1
    change 0 ≤ 1 + x.val / 10
    linarith

private theorem exact_normalizer : (∫ x, exactLikelihood x ∂unitLaw) = 21 / 20 := by
  unfold exactLikelihood
  have linear : Integrable (fun x : UnitDomain => x.val) unitLaw := unit_integrable continuous_id
  rw [integral_add (integrable_const _) (linear.div_const 10), integral_div, first_moment]
  simp [integral_const, measureReal_univ_eq_one]
  norm_num

private theorem constant_normalizer : (∫ _ : UnitDomain, (1 : ℝ) ∂unitLaw) = 1 := by
  simp [integral_const, measureReal_univ_eq_one]

private theorem exact_moment : (∫ x, x.val * exactLikelihood x ∂unitLaw) = 8 / 15 := by
  have add : (fun x : UnitDomain => x.val * exactLikelihood x) =
      (fun x => x.val + x.val ^ 2 / 10) := by
    funext x
    unfold exactLikelihood
    ring
  have linear : Integrable (fun x : UnitDomain => x.val) unitLaw := unit_integrable continuous_id
  have square : Integrable (fun x : UnitDomain => x.val ^ 2) unitLaw :=
    unit_integrable (f := fun x => x ^ 2) (by fun_prop)
  rw [add, integral_add linear (square.div_const 10), integral_div, first_moment, second_moment]
  norm_num

theorem posterior_reference :
    let posterior := normalizedPosterior unitLaw exactLikelihood (21 / 20)
    NoAtoms posterior ∧ (∫ x, x.val ∂posterior) = 32 / 63 := by
  dsimp only
  constructor
  · exact ⟨fun x => normalizedPosterior_absolutelyContinuous unitLaw exactLikelihood _
      (measure_singleton x)⟩
  · rw [integral_normalizedPosterior likelihood_integrable.1.aemeasurable likelihood_nonnegative
      (by norm_num) (fun x => x.val), exact_moment]
    norm_num

private theorem posterior_application :
    PosteriorSource.Application posteriorPacket unitLaw exactLikelihood (fun _ => 1) Subtype.val (51 / 100) := by
  have weighted : Integrable (fun x : UnitDomain => x.val * exactLikelihood x) unitLaw :=
    unit_integrable (f := fun x => x * (1 + x / 10)) (by fun_prop)
  have approximateWeighted : Integrable (fun x : UnitDomain => x.val * (1 : ℝ)) unitLaw :=
    unit_integrable (f := fun x => x * 1) (by fun_prop)
  refine ⟨likelihood_integrable, unit_integrable continuous_const, weighted, approximateWeighted,
    measurable_subtype_coe.aemeasurable,
    likelihood_nonnegative, Filter.Eventually.of_forall (fun _ => by norm_num),
    ?_, ?_, ?_, ?_, ?_⟩
  · simpa [posteriorPacket] using exact_normalizer
  · change (∫ _ : UnitDomain, (1 : ℝ) ∂unitLaw) = (posteriorPacket.profile.approximateNormalizer : ℝ)
    rw [constant_normalizer]
    norm_num [posteriorPacket]
  · simpa [posteriorPacket] using exact_moment
  · simpa [posteriorPacket] using first_moment
  · have approximate : (∫ x : UnitDomain, x.val ∂normalizedPosterior unitLaw (fun _ => 1) 1) =
        1 / 2 := by
      have nonnegative : 0 ≤ᵐ[unitLaw] (fun _ : UnitDomain => (1 : ℝ)) :=
        Filter.Eventually.of_forall fun _ => by norm_num
      rw [integral_normalizedPosterior aemeasurable_const nonnegative (by norm_num) (fun x : UnitDomain => x.val)]
      simpa only [mul_one, div_one] using first_moment
    change |(∫ x : UnitDomain, x.val ∂normalizedPosterior unitLaw (fun _ => 1)
      (posteriorPacket.profile.approximateNormalizer : ℝ)) - 51 / 100| ≤ _
    have normalizer : (posteriorPacket.profile.approximateNormalizer : ℝ) = 1 := by norm_num [posteriorPacket]
    rw [normalizer, approximate]
    norm_num [posteriorPacket, ForwardSource.Channels.total, channels, channel]

theorem posterior_applied_from_originals :
    PosteriorSource.Meaning posteriorSource posteriorRequest posteriorLaw likelihood {} 256
      posteriorSourcePin posteriorLawPin likelihoodPin ∧
    |(32 / 63 : ℝ) - 51 / 100| ≤ 3 / 25 := by
  obtain ⟨c, _, selected⟩ := Option.map_eq_some_iff.mp posterior_originals_replayed
  have packet : c.packet = posteriorPacket := congrArg Prod.fst selected
  have claim : c.claim = posteriorClaim := congrArg Prod.snd selected
  have applied :
      ∃ (prior : Measure (PosteriorSource.Parameters c.packet)) (_ : IsProbabilityMeasure prior)
        (exact approximate test : PosteriorSource.Parameters c.packet → ℝ),
        PosteriorSource.Application c.packet prior exact approximate test (51 / 100) ∧
        (∫ x, test x ∂normalizedPosterior prior exact (c.packet.profile.exactNormalizer : ℝ)) =
          32 / 63 := by
    rw [packet]
    refine ⟨unitLaw, unit_probability, exactLikelihood, (fun _ => 1), Subtype.val, posterior_application, ?_⟩
    simpa [posteriorPacket] using posterior_reference.2
  obtain ⟨prior, probability, exact, approximate, test, application, measured⟩ := applied
  letI := probability
  have checked := c.application_sound prior application
  have bound := checked.2.2.2.2.2.2
  rw [measured, claim] at bound
  exact ⟨checked.1, by simpa [posteriorClaim] using bound⟩

private noncomputable def objective (x : UnitDomain) : ℝ := x.val / 2 - x.val ^ 2

private theorem objective_integrable : Integrable objective unitLaw :=
  unit_integrable (f := fun x => x / 2 - x ^ 2) (by fun_prop)

theorem robust_uniform_reference : (∫ x, objective x ∂unitLaw) = -(1 / 12) := by
  unfold objective
  have linear : Integrable (fun x : UnitDomain => x.val) unitLaw := unit_integrable continuous_id
  have square : Integrable (fun x : UnitDomain => x.val ^ 2) unitLaw :=
    unit_integrable (f := fun x => x ^ 2) (by fun_prop)
  rw [integral_sub (linear.div_const 2) square, integral_div, first_moment, second_moment]
  norm_num

theorem robust_global_from_originals :
    RobustSource.Meaning robustSource robustRequest robustLaw dual {} 256 robustSourcePin robustLawPin dualPin ∧
    RobustSource.FeasibleValueAttained robustPacket ∧ RobustSource.GlobalUpper robustPacket 0 ∧
    (∫ x, objective x ∂unitLaw) ≤ 0 := by
  obtain ⟨c, _, selected⟩ := Option.map_eq_some_iff.mp robust_originals_replayed
  have packet : c.packet = robustPacket := congrArg Prod.fst selected
  obtain ⟨meaning, _, feasible, dualBound, _⟩ := c.global_bounds
  rw [packet] at feasible dualBound
  have bound : RobustSource.GlobalUpper robustPacket 0 := by simpa [robustPacket] using dualBound
  have obj : (fun x : RobustSource.Parameters robustPacket =>
      RobustSource.quadraticReal robustPacket.profile.objective x.val) = objective := by
    funext x
    norm_num [robustPacket, RobustSource.quadraticReal, objective]
    ring
  have moment : (fun x : RobustSource.Parameters robustPacket =>
      RobustSource.affineReal robustPacket.profile.moment x.val) = (fun x => x.val) := by
    funext x
    norm_num [robustPacket, RobustSource.affineReal]
  have admissible : Integrable (fun x : UnitDomain => x.val) unitLaw := unit_integrable continuous_id
  exact ⟨meaning, feasible, bound, by
    have uniform := @bound unitLaw unit_probability (obj.symm ▸ objective_integrable) (moment.symm ▸ admissible)
      (by
        rw [moment]
        change (∫ x : UnitDomain, x.val ∂unitLaw) = (robustPacket.profile.momentTarget : ℝ)
        rw [first_moment]
        norm_num [robustPacket])
    simpa only [obj] using uniform⟩

#print axioms posterior_originals_replayed
#print axioms zero_normalizer_lower_bound_refused
#print axioms stale_likelihood_refused
#print axioms robust_originals_replayed
#print axioms endpoint_only_dual_refused
#print axioms endpoint_residual_has_interior_dip
#print axioms posterior_reference
#print axioms posterior_applied_from_originals
#print axioms robust_uniform_reference
#print axioms robust_global_from_originals

end ContinuousUQFixture

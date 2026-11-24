import GeoLean.UQ.ForwardSource
import GeoLean.Statistics.Risk

/-! Apply the checked forward enclosure to one execution law and six
successive error channels. The marginal and execution event bounds are
separate premises about that application. -/
namespace GeoLean.UQ.ForwardExecution

open Set MeasureTheory GeoLean.Statistics ForwardSource
open scoped BigOperators

abbrev Input (packet : Packet) :=
  Icc (packet.profile.domain.lower : ℝ) (packet.profile.domain.upper : ℝ)

def reference (packet : Packet) (input : Input packet) : ℝ :=
  (packet.profile.output.slope : ℝ) * input.val + (packet.profile.output.intercept : ℝ)

def computed (packet : Packet) : Set ℝ :=
  Icc (packet.profile.computed.lower : ℝ) (packet.profile.computed.upper : ℝ)

def certified (packet : Packet) : Set ℝ :=
  Icc (packet.profile.certified.lower : ℝ) (packet.profile.certified.upper : ℝ)

def radius (channels : Channels) : Fin 6 → ℚ :=
  ![channels.distribution.bound.getD 0, channels.sampling.bound.getD 0,
    channels.discretization.bound.getD 0, channels.solver.bound.getD 0,
    channels.surrogate.bound.getD 0, channels.numerical.bound.getD 0]

def referenceFailure (packet : Packet) : Set (Input packet) :=
  (reference packet) ⁻¹' (computed packet)ᶜ

theorem referenceFailure_measurable (packet : Packet) : MeasurableSet (referenceFailure packet) :=
  measurableSet_Icc.compl.preimage
    ((measurable_const.mul measurable_subtype_coe).add measurable_const)

structure Application {Ω : Type*} [MeasurableSpace Ω] (packet : Packet)
    (joint : Measure Ω) (law : Measure (Input packet)) (input : Ω → Input packet)
    (trace : Fin 7 → Ω → ℝ) (numericalFailure : Set Ω) : Prop where
  input_measurable : Measurable input
  registered_marginal : joint.map input = law
  start : ∀ outcome, trace 0 outcome = reference packet (input outcome)
  reference_risk : Risk.Bound law (referenceFailure packet) (packet.confidence.statistical : ℝ)
  numerical_risk : Risk.Bound joint numericalFailure (packet.confidence.numerical : ℝ)
  error : ∀ outcome ∉ numericalFailure, ∀ i : Fin 6,
    |trace i.succ outcome - trace i.castSucc outcome| ≤ (radius packet.channels i : ℝ)
  output_measurable : Measurable (trace 6)

/-- Every channel contributes exactly one increment on a successful run. -/
theorem six_increment_error (bound : Fin 6 → ℚ) (trace : Fin 7 → ℝ)
    (checked : ∀ i : Fin 6, |trace i.succ - trace i.castSucc| ≤ (bound i : ℝ)) :
    |trace 6 - trace 0| ≤ ∑ i : Fin 6, (bound i : ℝ) := by
  let increment := fun i : Fin 6 => trace i.succ - trace i.castSucc
  have telescope : (∑ i, increment i) = trace 6 - trace 0 := by
    rw [Fin.sum_univ_six]
    change (trace 1 - trace 0) + (trace 2 - trace 1) + (trace 3 - trace 2) +
      (trace 4 - trace 3) + (trace 5 - trace 4) + (trace 6 - trace 5) = trace 6 - trace 0
    ring
  rw [← telescope]
  calc
    |∑ i, increment i| ≤ ∑ i, |increment i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 6, (bound i : ℝ) := Finset.sum_le_sum fun i _ => checked i

theorem trace_error (channels : Channels) (trace : Fin 7 → ℝ)
    (checked : ∀ i : Fin 6, |trace i.succ - trace i.castSucc| ≤ (radius channels i : ℝ)) :
    |trace 6 - trace 0| ≤ (channels.total : ℝ) := by
  simpa [Fin.sum_univ_six, radius, Channels.total] using six_increment_error (radius channels) trace checked

theorem trace_mem_certified {packet : Packet} (valid : packet.Valid) (trace : Fin 7 → ℝ)
    (starts : trace 0 ∈ computed packet)
    (increments : ∀ i : Fin 6, |trace i.succ - trace i.castSucc| ≤ (radius packet.channels i : ℝ)) :
    trace 6 ∈ certified packet := by
  have error := abs_le.mp (trace_error packet.channels trace increments)
  have lower : (packet.profile.certified.lower : ℝ) =
      (packet.profile.computed.lower : ℝ) - (packet.channels.total : ℝ) := by
    exact_mod_cast valid.2.2.2.2.2.1
  have upper : (packet.profile.certified.upper : ℝ) =
      (packet.profile.computed.upper : ℝ) + (packet.channels.total : ℝ) := by
    exact_mod_cast valid.2.2.2.2.2.2.1
  rcases starts with ⟨insideLower, insideUpper⟩
  change (packet.profile.certified.lower : ℝ) ≤ trace 6 ∧ trace 6 ≤ (packet.profile.certified.upper : ℝ)
  rw [lower, upper]
  exact ⟨by linarith only [insideLower, error.1], by linarith only [insideUpper, error.2]⟩

theorem execution_risk {Ω : Type*} [MeasurableSpace Ω] {packet : Packet}
    (joint : Measure Ω) [IsProbabilityMeasure joint] {law : Measure (Input packet)}
    {input : Ω → Input packet} {trace : Fin 7 → Ω → ℝ} {numericalFailure : Set Ω}
    (valid : packet.Valid) (application : Application packet joint law input trace numericalFailure) :
    Risk.Bound joint ((trace 6) ⁻¹' (certified packet)ᶜ) (packet.confidence.total : ℝ) := by
  have statistical : Risk.Bound joint (input ⁻¹' referenceFailure packet) ↑packet.confidence.statistical := by
    refine ⟨?_⟩
    rw [← map_measureReal_apply application.input_measurable (referenceFailure_measurable packet),
      application.registered_marginal]
    exact application.reference_risk.bound
  have inclusion : (trace 6) ⁻¹' (certified packet)ᶜ ⊆
      input ⁻¹' referenceFailure packet ∪ numericalFailure := by
    intro outcome outside
    by_contra uncovered
    have safe : outcome ∉ numericalFailure := fun failed => uncovered (Or.inr failed)
    have inReference : reference packet (input outcome) ∈ computed packet := by
      by_contra failed
      exact uncovered (Or.inl failed)
    apply outside
    exact trace_mem_certified valid (fun i => trace i outcome)
      (by simpa only [application.start] using inReference) (application.error outcome safe)
  have combined := Risk.union joint statistical application.numerical_risk
  have budget : (packet.confidence.statistical : ℝ) + (packet.confidence.numerical : ℝ) =
      (packet.confidence.total : ℝ) := by exact_mod_cast valid.2.1.2.2.2.2.1
  refine ⟨(measureReal_mono inclusion).trans (combined.bound.trans ?_)⟩
  rw [budget]
  exact min_le_right _ _

theorem execution_coverage {Ω : Type*} [MeasurableSpace Ω] {packet : Packet}
    (joint : Measure Ω) [IsProbabilityMeasure joint] {law : Measure (Input packet)}
    {input : Ω → Input packet} {trace : Fin 7 → Ω → ℝ} {numericalFailure : Set Ω}
    (valid : packet.Valid) (application : Application packet joint law input trace numericalFailure) :
    1 - (packet.confidence.total : ℝ) ≤ (joint.map (trace 6)).real (certified packet) := by
  have gap := (execution_risk joint valid application).bound
  have measurable : MeasurableSet (certified packet) := measurableSet_Icc
  rw [preimage_compl, measureReal_compl (measurable.preimage application.output_measurable),
    measureReal_univ_eq_one] at gap
  rw [map_measureReal_apply application.output_measurable measurable]
  linarith only [gap]

theorem certified_subset_request {source request lawBytes pushBytes limits bits sourceDigest lawDigest pushDigest}
    (certificate : OriginalCertificate source request lawBytes pushBytes limits bits sourceDigest lawDigest pushDigest) :
    certified certificate.packet ⊆
      Icc (-(certificate.claim.endToEndUpper : ℝ)) (certificate.claim.endToEndUpper : ℝ) := by
  have requested : max |(certificate.packet.profile.certified.lower : ℝ)|
      |(certificate.packet.profile.certified.upper : ℝ)| ≤ certificate.claim.endToEndUpper := by
    exact_mod_cast certificate.request_accepts.2.1
  intro output inside
  obtain ⟨lower, upper⟩ := inside
  change -(certificate.claim.endToEndUpper : ℝ) ≤ output ∧ output ≤ (certificate.claim.endToEndUpper : ℝ)
  exact ⟨(abs_le.mp (le_max_left _ _ |>.trans requested)).1.trans lower,
    upper.trans (abs_le.mp (le_max_right _ _ |>.trans requested)).2⟩

/-- The application theorem is tied to the selected original certificate,
including the separately submitted request's output and risk ceilings. -/
theorem original_execution_coverage {source request lawBytes pushBytes limits bits
    sourceDigest lawDigest pushDigest}
    (certificate : OriginalCertificate source request lawBytes pushBytes limits bits
      sourceDigest lawDigest pushDigest)
    {Ω : Type*} [MeasurableSpace Ω] (joint : Measure Ω) [IsProbabilityMeasure joint]
    {law : Measure (Input certificate.packet)} {input : Ω → Input certificate.packet}
    {trace : Fin 7 → Ω → ℝ} {numericalFailure : Set Ω}
    (application : Application certificate.packet joint law input trace numericalFailure) :
    Meaning source request lawBytes pushBytes limits bits sourceDigest lawDigest pushDigest ∧
      1 - (certificate.claim.totalRiskUpper : ℝ) ≤ (joint.map (trace 6)).real
        (Icc (-(certificate.claim.endToEndUpper : ℝ)) (certificate.claim.endToEndUpper : ℝ)) := by
  have budget : (certificate.packet.confidence.total : ℝ) ≤ (certificate.claim.totalRiskUpper : ℝ) := by
    exact_mod_cast certificate.request_accepts.2.2
  have bounds := certified_subset_request certificate
  rw [map_measureReal_apply application.output_measurable measurableSet_Icc]
  have coverage := execution_coverage joint certificate.numeric_valid application
  have measurable : MeasurableSet (certified certificate.packet) := measurableSet_Icc
  rw [map_measureReal_apply application.output_measurable measurable] at coverage
  exact ⟨certificate.source_meaning,
    (sub_le_sub_left budget 1).trans (coverage.trans (measureReal_mono (preimage_mono bounds)))⟩

/-- The same execution also bounds the failure event for the interval in the
original request, using the one joint-law risk budget. -/
theorem original_execution_failure_bound {source request lawBytes pushBytes limits bits
    sourceDigest lawDigest pushDigest}
    (certificate : OriginalCertificate source request lawBytes pushBytes limits bits
      sourceDigest lawDigest pushDigest)
    {Ω : Type*} [MeasurableSpace Ω] (joint : Measure Ω) [IsProbabilityMeasure joint]
    {law : Measure (Input certificate.packet)} {input : Ω → Input certificate.packet}
    {trace : Fin 7 → Ω → ℝ} {numericalFailure : Set Ω}
    (application : Application certificate.packet joint law input trace numericalFailure) :
    Meaning source request lawBytes pushBytes limits bits sourceDigest lawDigest pushDigest ∧
      Risk.Bound joint ((trace 6) ⁻¹'
        (Icc (-(certificate.claim.endToEndUpper : ℝ)) (certificate.claim.endToEndUpper : ℝ))ᶜ)
        (certificate.claim.totalRiskUpper : ℝ) := by
  have budget : (certificate.packet.confidence.total : ℝ) ≤ (certificate.claim.totalRiskUpper : ℝ) := by
    exact_mod_cast certificate.request_accepts.2.2
  have inclusion := preimage_mono (f := trace 6) (compl_subset_compl.mpr (certified_subset_request certificate))
  have risk := execution_risk joint certificate.numeric_valid application
  exact ⟨certificate.source_meaning, ⟨(measureReal_mono inclusion).trans (risk.bound.trans budget)⟩⟩

#print axioms six_increment_error
#print axioms trace_error
#print axioms trace_mem_certified
#print axioms execution_risk
#print axioms execution_coverage
#print axioms certified_subset_request
#print axioms original_execution_coverage
#print axioms original_execution_failure_bound

end GeoLean.UQ.ForwardExecution

import GeoLean.UQ.ForwardExecution
import GeoLean.Statistics.DependentRiskSource

/-! Charge source-indexed failure events once across the registered forward
reference and its six successive numerical increments. -/
namespace GeoLean.UQ.ForwardJointExecution

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.DependentRiskSource
open GeoLean.UQ.ForwardExecution
open MeasureTheory Set

structure Roles where
  reference : SourceIndex
  distribution : SourceIndex
  sampling : SourceIndex
  discretization : SourceIndex
  solver : SourceIndex
  surrogate : SourceIndex
  numerical : SourceIndex
  deriving DecidableEq

def Roles.channel (roles : Roles) : Fin 6 → SourceIndex :=
  ![roles.distribution, roles.sampling, roles.discretization, roles.solver, roles.surrogate, roles.numerical]

def Roles.events (roles : Roles) : List SourceIndex :=
  roles.reference :: List.ofFn roles.channel

def Roles.Matches (roles : Roles) (declared : Declaration) : Prop :=
  declared.uses = roles.events ∧ (declared.events.map SourceIndex.digest).Nodup

instance (roles : Roles) (declared : Declaration) : Decidable (roles.Matches declared) := by
  unfold Roles.Matches
  infer_instance

theorem Roles.charged_only_once {roles : Roles} {declared : Declaration}
    (exact : roles.Matches declared) (valid : declared.Valid) {event : SourceIndex} (used : event ∈ roles.events) :
    (declared.events.map SourceIndex.digest).count event.digest = 1 := by
  have charged := (declared.charged_once valid).2 event (exact.1.symm ▸ used)
  exact List.count_eq_one_of_mem exact.2 (List.mem_map.mpr ⟨event, charged, rfl⟩)

variable {Ω : Type*} [MeasurableSpace Ω] {packet : ForwardSource.Packet}
  {declared : Declaration} {roles : Roles}

structure Application (packet : ForwardSource.Packet) (roles : Roles) {declared : Declaration}
    (selected : Interpretation (Ω := Ω) declared) (inputLaw : Measure (Input packet))
    (input : Ω → Input packet) (trace : Fin 7 → Ω → ℝ) : Prop where
  input_measurable : Measurable input
  input_marginal : selected.law.map input = inputLaw
  exact_reference : ∀ world, trace 0 world = reference packet (input world)
  reference_failure : input ⁻¹' referenceFailure packet ⊆ selected.event roles.reference
  channel_error : ∀ i world, world ∉ selected.event (roles.channel i) →
    |trace i.succ world - trace i.castSucc world| ≤ (radius packet.channels i : ℝ)
  output_measurable : Measurable (trace 6)

variable {inputLaw : Measure (Input packet)} {input : Ω → Input packet} {trace : Fin 7 → Ω → ℝ}

/-- A single event may support several local increments. Success of every
retained role suffices for the final enclosure under that same execution. -/
theorem good_execution_enclosed_of_uses (valid : packet.Valid)
    (rolesUsed : ∀ event ∈ roles.events, event ∈ declared.uses)
    (selected : Interpretation (Ω := Ω) declared)
    (application : Application packet roles selected inputLaw input trace) :
    (eventUnion selected.event declared.uses)ᶜ ⊆ (trace 6) ⁻¹' (certified packet) := by
  intro world successful
  have noFailure {original : SourceIndex} (enrolled : original ∈ roles.events) :
      world ∉ selected.event original := by
    intro failed
    exact successful ⟨original, rolesUsed original enrolled, failed⟩
  have exactInput : reference packet (input world) ∈ computed packet := by
    by_contra outside
    exact noFailure List.mem_cons_self (application.reference_failure outside)
  apply trace_mem_certified valid (fun i => trace i world)
  · simpa only [application.exact_reference] using exactInput
  · intro i
    apply application.channel_error i world
    exact noFailure (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩))

theorem good_execution_enclosed (valid : packet.Valid) (rolesExact : roles.Matches declared)
    (selected : Interpretation (Ω := Ω) declared)
    (application : Application packet roles selected inputLaw input trace) :
    (eventUnion selected.event declared.uses)ᶜ ⊆ (trace 6) ⁻¹' (certified packet) :=
  good_execution_enclosed_of_uses valid (fun _ event => rolesExact.1.symm ▸ event) selected application

theorem dependent_output_coverage (valid : packet.Valid) (rolesExact : roles.Matches declared)
    (riskValid : declared.Valid) (selected : Interpretation (Ω := Ω) declared)
    (application : Application packet roles selected inputLaw input trace) :
    selected.law.map input = inputLaw ∧
      1 - (declared.total : ℝ) ≤ (selected.law.map (trace 6)).real (certified packet) := by
  letI := selected.probability
  refine ⟨application.input_marginal, ?_⟩
  have measurable : MeasurableSet (certified packet) := measurableSet_Icc
  rw [map_measureReal_apply application.output_measurable measurable]
  exact (declared.dependent_success riskValid selected).trans
    (measureReal_mono (good_execution_enclosed valid rolesExact selected application))

#print axioms Roles.charged_only_once
#print axioms good_execution_enclosed
#print axioms dependent_output_coverage

end GeoLean.UQ.ForwardJointExecution

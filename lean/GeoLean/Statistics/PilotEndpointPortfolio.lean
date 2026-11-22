import GeoLean.Statistics.PilotEndpointRisk
import GeoLean.Statistics.DependentRiskSource

/-! Separate endpoint decisions and one declared dependent portfolio law. -/
namespace GeoLean.Statistics.PilotEndpointRisk

open GeoLean.General (SourceIndex)
open GeoLean.Scientific.Measures (Value)
open GeoLean.Statistics.JointProxyInference (Band)
open MeasureTheory

structure Scope where
  study : SourceIndex
  candidate : SourceIndex
  law : SourceIndex
  assessmentProcedure : SourceIndex
  deriving DecidableEq

inductive ThreatKind where
  | numerical
  | sampling
  | calibration
  | forcing
  | rareEvent
  | execution
  | selection
  deriving DecidableEq, Repr

structure Threat where
  kind : ThreatKind
  original : SourceIndex
  deriving DecidableEq

structure Case where
  criterion : Criterion
  observation : Observation
  threats : List Threat
  deriving DecidableEq

def Case.events (entry : Case) : List SourceIndex := entry.threats.map Threat.original

def Case.decision (entry : Case) : Decision := assess entry.criterion entry.observation

def Case.Valid (entry : Case) (scope : Scope) : Prop :=
  entry.criterion.Valid ∧ entry.criterion.law = scope.law ∧
    entry.observation.SameScope entry.criterion ∧
    entry.observation.observedBlocks <+: entry.criterion.registration.support ∧
    (∀ band ∈ entry.observation.estimate.toList, band.Ordered)

instance (entry : Case) (scope : Scope) : Decidable (entry.Valid scope) := by
  unfold Case.Valid
  infer_instance

structure Declaration where
  originals : Scope
  cohort : Cohort
  cases : List Case
  risk : DependentRiskSource.Declaration
  deriving DecidableEq

def Declaration.Valid (selected : Declaration) : Prop :=
  selected.cohort.Valid ∧ selected.cases.map (fun entry => entry.criterion.registration) = selected.cohort.registrations ∧
    (selected.cases.map (fun entry => entry.observation.original)).Nodup ∧
    (∀ entry ∈ selected.cases, entry.Valid selected.originals) ∧
    selected.risk.law = selected.originals.law ∧
    selected.risk.uses = selected.cases.flatMap Case.events ∧ selected.risk.Valid

instance (selected : Declaration) : Decidable selected.Valid := by
  unfold Declaration.Valid
  infer_instance

def Declaration.CompletePass (selected : Declaration) : Prop :=
  selected.cases ≠ [] ∧ ∀ entry ∈ selected.cases, entry.decision = .pass

instance (selected : Declaration) : Decidable selected.CompletePass := by
  unfold Declaration.CompletePass
  infer_instance

def Declaration.decision (selected : Declaration) : Decision :=
  if selected.CompletePass then .pass
  else if ∃ entry ∈ selected.cases, entry.decision = .adverse then .adverse else .unresolved

theorem Declaration.passing_means_every_endpoint (selected : Declaration) :
    selected.decision = .pass ↔ selected.CompletePass := by
  unfold Declaration.decision
  split_ifs <;> simp_all

theorem Declaration.adverse_endpoint_retained {selected : Declaration} {entry : Case}
    (registered : entry ∈ selected.cases) (adverse : entry.decision = .adverse) : selected.decision = .adverse := by
  have notAll : ¬ selected.CompletePass := by
    intro passed
    have both := passed.2 entry registered
    rw [adverse] at both
    cases both
  exact if_neg notAll |>.trans (if_pos ⟨entry, registered, adverse⟩)

structure Interpretation (Ω : Type*) [MeasurableSpace Ω] (selected : Declaration) where
  originals : Scope
  exact_scope : originals = selected.originals
  jointRisk : DependentRiskSource.Interpretation (Ω := Ω) selected.risk
  target : (entry : Case) → Ω → Value entry.criterion.metric ℝ
  encloses : ∀ entry ∈ selected.cases, ∀ ω,
    ω ∉ DependentRiskSource.eventUnion jointRisk.event entry.events →
    ∀ band, entry.observation.estimate = some band → band.Contains (target entry ω).value

def Interpretation.missedEndpoint {Ω : Type*} [MeasurableSpace Ω] {selected : Declaration}
    (meaning : Interpretation Ω selected) : Set Ω :=
  {ω | ∃ entry ∈ selected.cases, ¬ entry.criterion.target (meaning.target entry ω)}

theorem Interpretation.each_target_on_common_success {Ω : Type*} [MeasurableSpace Ω] {selected : Declaration}
    (meaning : Interpretation Ω selected) (valid : selected.Valid) (passed : selected.decision = .pass) {ω : Ω}
    (successful : ω ∉ DependentRiskSource.eventUnion meaning.jointRisk.event selected.risk.uses) :
    ∀ entry ∈ selected.cases, entry.criterion.target (meaning.target entry ω) := by
  intro entry enrolled
  have accepted := (selected.passing_means_every_endpoint.mp passed).2 entry enrolled
  obtain ⟨_, _, band, measured, _, _⟩ := assess_pass_evidence accepted
  have rowSuccess : ω ∉ DependentRiskSource.eventUnion meaning.jointRisk.event entry.events := by
    rintro ⟨source, present, failure⟩
    apply successful
    exact ⟨source, by rw [valid.2.2.2.2.2.1]; exact List.mem_flatMap.mpr ⟨entry, enrolled, present⟩, failure⟩
  exact assess_pass_threshold accepted measured (meaning.encloses entry enrolled ω rowSuccess band measured)

theorem Interpretation.joint_failure_upper {Ω : Type*} [MeasurableSpace Ω] {selected : Declaration}
    (meaning : Interpretation Ω selected) (valid : selected.Valid) (passed : selected.decision = .pass) :
    Risk.Bound meaning.jointRisk.law meaning.missedEndpoint (selected.risk.total : ℝ) := by
  letI := meaning.jointRisk.probability
  have included : meaning.missedEndpoint ⊆ DependentRiskSource.eventUnion meaning.jointRisk.event selected.risk.uses := by
    rintro ω ⟨entry, enrolled, misses⟩
    by_contra successful
    exact misses (meaning.each_target_on_common_success valid passed successful entry enrolled)
  exact ⟨(measureReal_mono included).trans
    (selected.risk.dependent_union valid.2.2.2.2.2.2 meaning.jointRisk).bound⟩

#print axioms Declaration.passing_means_every_endpoint
#print axioms Declaration.adverse_endpoint_retained
#print axioms Interpretation.each_target_on_common_success
#print axioms Interpretation.joint_failure_upper

end GeoLean.Statistics.PilotEndpointRisk

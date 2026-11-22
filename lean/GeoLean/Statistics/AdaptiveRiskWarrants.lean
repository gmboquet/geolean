import GeoLean.Statistics.AdaptiveRiskUse
import GeoLean.Statistics.ImportanceMomentSource
import GeoLean.Statistics.PredictableSequenceSource
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! Transport the exact scientific event from each original warrant to its charged ticket. -/
namespace GeoLean.Statistics.AdaptiveRiskUse

open GeoLean.General (SourceIndex)
open GeoLean.Wire (Limits)
open MeasureTheory MeasureTheory.Measure

structure StoppedWarrant {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (selected : Declaration) (ticket : Ticket) (law : Measure Ω) (event : Set Ω) where
  requestBytes : List UInt8
  reportBytes : List UInt8
  limits : Limits
  certificate : PredictableSequenceSource.OriginalCertificate requestBytes reportBytes limits
  meaning : PredictableSequenceSource.Interpretation (Ω := Ω) certificate.selected
  stopping : PredictableSequenceSource.RegisteredStopping meaning
  exact_law_original : certificate.selected.originals.law = selected.law
  exact_method : ticket.method = .registeredStop certificate.selected.originals.filtration stopping.original
  exact_warrant_size : ticket.marginal.warrant.bytes = reportBytes.length
  exact_law : law = meaning.law
  exact_event : event = {ω | meaning.misses (stopping.time ω) ω}
  charged_risk : certificate.packet.globalRisk ≤ ticket.marginal.risk

theorem StoppedWarrant.bound {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {selected : Declaration} {ticket : Ticket} {law : Measure Ω} {event : Set Ω}
    (warrant : StoppedWarrant selected ticket law event) : Risk.Bound law event (ticket.marginal.risk : ℝ) := by
  have coverage := warrant.certificate.checked.at_registered_stop warrant.meaning warrant.stopping
  have sameMass := congrArg₂ (fun (measure : Measure Ω) (set : Set Ω) => measure.real set)
    warrant.exact_law warrant.exact_event
  exact ⟨sameMass.trans_le (coverage.trans (by exact_mod_cast warrant.charged_risk))⟩

structure ImportanceWarrant {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (ticket : Ticket) (law : Measure Ω) (event : Set Ω) where
  requestBytes : List UInt8
  reportBytes : List UInt8
  limits : Limits
  certificate : ImportanceMomentSource.OriginalCertificate requestBytes reportBytes limits
  meaning : ImportanceMomentSource.Interpretation (Ω := Ξ) certificate.selected
  exact_method : ticket.method = .importance certificate.selected.count certificate.selected.scope.targetLaw
    certificate.selected.scope.proposalLaw certificate.selected.scope.event certificate.selected.scope.densityWarrant
    certificate.selected.scope.momentWarrant certificate.selected.scope.enclosureRule
  exact_warrant_size : ticket.marginal.warrant.bytes = reportBytes.length
  samples : Ω → Fin certificate.selected.count → Ξ
  sample_law : MeasurePreserving samples law (Importance.samples meaning.proposal certificate.selected.count)
  failure_measurable : MeasurableSet meaning.failure
  exact_event : event = samples ⁻¹' meaning.failure
  charged_risk : certificate.reported.failureUpper ≤ ticket.marginal.risk

theorem ImportanceWarrant.bound {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ticket : Ticket} {law : Measure Ω} {event : Set Ω} (warrant : ImportanceWarrant (Ξ := Ξ) ticket law event) :
    Risk.Bound law event (ticket.marginal.risk : ℝ) := by
  have coverage := warrant.certificate.conditional_coverage warrant.meaning
  refine ⟨?_⟩
  rw [warrant.exact_event, warrant.sample_law.measureReal_preimage warrant.failure_measurable.nullMeasurableSet]
  exact coverage.trans (by exact_mod_cast warrant.charged_risk)

/-- Actual sampling must independently specify how acquired worlds reproduce
the declared law. No constructor of an original risk report supplies this. -/
structure StudySampling {Ω Acquired : Type*} [MeasurableSpace Ω] [MeasurableSpace Acquired]
    (selected : Declaration) (meaning : DependentRiskSource.Interpretation (Ω := Ω) selected.riskPlan) where
  acquisition : SourceIndex
  custody : SourceIndex
  protectedOriginals : List SourceIndex
  exact_protected : protectedOriginals = selected.roles.protectedInputs
  acquired : Measure Acquired
  extract : Acquired → Ω
  correspondence : MeasurePreserving extract acquired meaning.law

theorem StudySampling.family_bound {Ω Acquired : Type*} [MeasurableSpace Ω] [MeasurableSpace Acquired]
    {selected : Declaration} {meaning : DependentRiskSource.Interpretation (Ω := Ω) selected.riskPlan}
    (valid : selected.Valid) (studied : StudySampling (Acquired := Acquired) selected meaning) :
    let outcomes := DependentRiskSource.eventUnion meaning.event selected.riskPlan.uses
    studied.acquired.real (studied.extract ⁻¹' outcomes) ≤ (selected.riskPlan.total : ℝ) := by
  have occurrences := DependentRiskSource.measurable_eventUnion meaning.event selected.riskPlan.uses
    meaning.measurable_events
  dsimp only
  rw [studied.correspondence.measureReal_preimage occurrences.nullMeasurableSet]
  exact (selected.riskPlan.dependent_union valid.2.2.2.2 meaning).bound

#print axioms StoppedWarrant.bound
#print axioms ImportanceWarrant.bound
#print axioms StudySampling.family_bound

end GeoLean.Statistics.AdaptiveRiskUse

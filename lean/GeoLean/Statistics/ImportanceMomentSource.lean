import GeoLean.General.ScientificTypes
import GeoLean.Statistics.ImportanceMoment

/-! Independently selected scope for the original moment-based rare-event method. -/
namespace GeoLean.Statistics.ImportanceMomentSource

open GeoLean.General (SourceIndex)
open MeasureTheory ImportanceMoment

structure Scope where
  targetLaw : SourceIndex
  proposalLaw : SourceIndex
  event : SourceIndex
  densityWarrant : SourceIndex
  momentWarrant : SourceIndex
  enclosureRule : SourceIndex
  deriving DecidableEq

structure Declaration where
  scope : Scope
  count : ℕ
  secondMoment : ℚ
  radius : ℚ
  maximumRisk : ℚ
  deriving DecidableEq

def Declaration.failureUpper (declared : Declaration) : ℚ :=
  declared.secondMoment / ((declared.count : ℚ) * declared.radius ^ 2)

def Declaration.Valid (declared : Declaration) : Prop :=
  0 < declared.count ∧ 0 ≤ declared.secondMoment ∧ 0 < declared.radius ∧
    0 ≤ declared.maximumRisk ∧ declared.failureUpper ≤ declared.maximumRisk ∧ declared.maximumRisk ≤ 1

instance (declared : Declaration) : Decidable declared.Valid := by
  unfold Declaration.Valid
  infer_instance

structure RiskReport where
  declared : Declaration
  failureUpper : ℚ

structure Certificate (selected : Declaration) (reported : RiskReport) : Type where
  original_scope : reported.declared = selected
  valid : selected.Valid
  original_bound : reported.failureUpper = selected.failureUpper

inductive Failure where
  | scopeMismatch
  | invalidPolicy
  | boundMismatch
  deriving DecidableEq, Repr

def check (selected : Declaration) (reported : RiskReport) : Except Failure (Certificate selected reported) :=
  if scope : reported.declared = selected then
    if valid : selected.Valid then
      if risk : reported.failureUpper = selected.failureUpper then
        .ok ⟨scope, valid, risk⟩
      else .error .boundMismatch
    else .error .invalidPolicy
  else .error .scopeMismatch

/-- All mathematical premises refer to the same original target, proposal,
event and numerical procedure. A producer or verifier must establish them. -/
structure Interpretation {Ω : Type*} [MeasurableSpace Ω] (selected : Declaration) where
  originals : Scope
  exact_scope : originals = selected.scope
  target : Measure Ω
  target_probability : IsProbabilityMeasure target
  proposal : Measure Ω
  proposal_probability : IsProbabilityMeasure proposal
  event : Set Ω
  density : EventDensity target proposal event
  square_integrable : MemLp density.weight 2 proposal
  second_moment : (∫ x, (density.weight x) ^ 2 ∂proposal) ≤ (selected.secondMoment : ℝ)
  lower : Fin selected.count → (Fin selected.count → Ω) → ℝ
  upper : Fin selected.count → (Fin selected.count → Ω) → ℝ
  enclosure : ∀ i sample, lower i sample ≤ density.draw i sample ∧ density.draw i sample ≤ upper i sample

def Interpretation.failure {Ω : Type*} [MeasurableSpace Ω] {selected : Declaration}
    (interpretation : Interpretation (Ω := Ω) selected) : Set (Fin selected.count → Ω) :=
  {sample | ¬ (max 0 (numericalLower interpretation.lower selected.radius sample) ≤
      interpretation.target.real interpretation.event ∧ interpretation.target.real interpretation.event ≤
    min 1 (numericalUpper interpretation.upper selected.radius sample))}

theorem Certificate.conditional_coverage {Ω : Type*} [MeasurableSpace Ω]
    {selected : Declaration} {reported : RiskReport}
    (checked : Certificate selected reported) (interpretation : Interpretation (Ω := Ω) selected) :
    (Importance.samples interpretation.proposal selected.count).real interpretation.failure ≤
      (reported.failureUpper : ℝ) := by
  letI := interpretation.proposal_probability
  letI := interpretation.target_probability
  have positiveRadius : 0 < (selected.radius : ℝ) := by exact_mod_cast checked.valid.2.2.1
  have coverage := interpretation.density.enclosed_coverage interpretation.square_integrable
    checked.valid.1 positiveRadius interpretation.second_moment interpretation.lower interpretation.upper
    interpretation.enclosure
  simpa only [Interpretation.failure, checked.original_bound, Declaration.failureUpper, Rat.cast_div,
    Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast] using coverage

theorem Certificate.within_risk_budget {selected : Declaration} {reported : RiskReport}
    (checked : Certificate selected reported) : reported.failureUpper ≤ selected.maximumRisk :=
  checked.original_bound ▸ checked.valid.2.2.2.2.1

#print axioms Certificate.conditional_coverage
#print axioms Certificate.within_risk_budget

end GeoLean.Statistics.ImportanceMomentSource

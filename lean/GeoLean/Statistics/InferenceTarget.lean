import GeoLean.Statistics.StatisticalProgram

/-! Selected inference targets and the narrower authority of diagnostics. -/
namespace GeoLean.Statistics.InferenceTarget

open GeoLean.General (SourceIndex)
open GeoLean.Scientific.Measures (Ty)

inductive Conditioning where
  | full (observation : SourceIndex)
  | summary (summaryMap observedSummary : SourceIndex)
  | approximate (summaryMap observedSummary discrepancy : SourceIndex) (tolerance : ℚ)
  deriving DecidableEq

def Conditioning.Valid : Conditioning → Prop
  | .full _ | .summary .. => True
  | .approximate _ _ _ tolerance => 0 ≤ tolerance

instance (condition : Conditioning) : Decidable condition.Valid := by
  cases condition <;> unfold Conditioning.Valid <;> infer_instance

inductive BoundClaim where
  | outer
  | sharp
  | attained
  deriving DecidableEq

inductive Alignment where
  | commonTarget (warrant : SourceIndex)
  | transported (map : SourceIndex)
  deriving DecidableEq

inductive Hypothesis where
  | pointNull (value : ℚ)
  | equivalence (lower upper : ℚ)
  deriving DecidableEq

def Hypothesis.Valid : Hypothesis → Prop
  | .pointNull _ => True
  | .equivalence lower upper => lower < upper

instance (hypothesis : Hypothesis) : Decidable hypothesis.Valid := by
  cases hypothesis <;> unfold Hypothesis.Valid <;> infer_instance

inductive Direction where
  | minimize
  | maximize
  deriving DecidableEq

inductive WindowEvolution where
  | stationary (warrant : SourceIndex)
  | varying (family : SourceIndex)
  deriving DecidableEq

inductive Target where
  | posterior (generativeLaw simulator prior : SourceIndex) (conditioning : Conditioning)
  | deterministicInverse (forward compatibleClass measurements : SourceIndex)
  | observational (law population measurementSupport : SourceIndex)
  | causal (compatibleClass observedLaw intervention : SourceIndex) (lower upper : BoundClaim)
  | learned (evaluationLaw predictor evaluationPopulation loss : SourceIndex)
  | metaAnalysis (studyRoster dependence : SourceIndex) (alignment : Alignment)
  | hypothesis (law population registration : SourceIndex) (comparison : Hypothesis)
  | optimization (feasibleClass objective : SourceIndex) (direction : Direction) (requestedGap : ℚ)
  | streaming (law window : SourceIndex) (evolution : WindowEvolution) (stopping : StatisticalProgram.Stopping)
  deriving DecidableEq

def Target.Valid : Target → Prop
  | .posterior _ _ _ conditioning => conditioning.Valid
  | .hypothesis _ _ _ comparison => comparison.Valid
  | .optimization _ _ _ gap => 0 ≤ gap
  | .deterministicInverse .. | .observational .. | .causal .. | .learned .. | .metaAnalysis .. | .streaming .. => True

instance (target : Target) : Decidable target.Valid := by
  cases target <;> unfold Target.Valid <;> infer_instance

structure Request where
  original : SourceIndex
  candidate : SourceIndex
  estimand : SourceIndex
  method : SourceIndex
  outputType : Ty
  target : Target
  deriving DecidableEq

def Request.Valid (request : Request) : Prop :=
  request.outputType.Valid ∧ request.target.Valid

instance (request : Request) : Decidable request.Valid := by
  unfold Request.Valid
  infer_instance

inductive DiagnosticPurpose where
  | simulationRank
  | convergence
  | numericalResidual
  | predictiveCheck
  deriving DecidableEq

structure Diagnostic where
  selected : Request
  purpose : DiagnosticPurpose
  evaluationScope : SourceIndex
  outcome : SourceIndex
  deriving DecidableEq

inductive Authority where
  | descriptive
  | targetEvidence
  deriving DecidableEq

/-- The consumer supplies the registered method proposition on the exact request.
An observed diagnostic has only its original request correspondence. -/
inductive Report (selected : Request) (conclusion : Request → Prop) where
  | diagnostic (record : Diagnostic) (corresponds : record.selected = selected)
  | established (warrant : SourceIndex) (valid : selected.Valid) (proof : conclusion selected)

def Report.authority {selected : Request} {conclusion : Request → Prop} : Report selected conclusion → Authority
  | .diagnostic .. => .descriptive
  | .established .. => .targetEvidence

theorem Report.target_requires_proof {selected : Request} {conclusion : Request → Prop}
    (report : Report selected conclusion) (authority : report.authority = .targetEvidence) :
    selected.Valid ∧ conclusion selected := by
  cases report with
  | diagnostic record corresponds => cases authority
  | established warrant valid proof => exact ⟨valid, proof⟩

theorem Report.diagnostic_keeps_exact_selected_request {selected : Request} {conclusion : Request → Prop}
    (report : Report selected conclusion) (scope : report.authority = .descriptive) :
    ∃ record : Diagnostic, record.selected = selected ∧ ∃ corresponds, report = .diagnostic record corresponds := by
  cases report with
  | diagnostic record corresponds => exact ⟨record, corresponds, corresponds, rfl⟩
  | established warrant valid proof => cases scope

theorem Conditioning.full_ne_summary (observed summaryMap summary : SourceIndex) :
    Conditioning.full observed ≠ Conditioning.summary summaryMap summary := by
  intro exact
  cases exact

theorem Conditioning.full_ne_approximate (observed summaryMap summary discrepancy : SourceIndex) (tolerance : ℚ) :
    Conditioning.full observed ≠ Conditioning.approximate summaryMap summary discrepancy tolerance := by
  intro exact
  cases exact

theorem Target.posterior_ne_deterministic (law simulator prior forward compatibleClass measurements : SourceIndex)
    (conditioning : Conditioning) :
    Target.posterior law simulator prior conditioning ≠ Target.deterministicInverse forward compatibleClass measurements := by
  intro exact
  cases exact

#print axioms Report.target_requires_proof
#print axioms Report.diagnostic_keeps_exact_selected_request
#print axioms Conditioning.full_ne_summary
#print axioms Conditioning.full_ne_approximate
#print axioms Target.posterior_ne_deterministic

end GeoLean.Statistics.InferenceTarget

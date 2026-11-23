import GeoLean.Statistics.InferenceTarget
import GeoLean.Statistics.StatisticalProgramReplay
import GeoLean.Statistics.PredictableSequenceSource

/-! Original window and complete trace correspondence for a streaming claim. -/
namespace GeoLean.Statistics.StreamingTarget

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.InferenceTarget (Request WindowEvolution)
open GeoLean.Statistics.StatisticalProgram (Stopping)
open GeoLean.Statistics.StatisticalProgramReplay (OriginalCertificate)
open GeoLean.Wire (Limits)
open MeasureTheory

structure Window where
  original : SourceIndex
  clock : SourceIndex
  opensAt : ℕ
  closesAt : ℕ
  maximumAttempts : ℕ
  deriving DecidableEq

structure Run (selected : Request) where
  window : Window
  evolution : WindowEvolution
  requestBytes : List UInt8
  traceBytes : List UInt8
  reportBytes : List UInt8
  limits : Limits
  original : OriginalCertificate requestBytes traceBytes reportBytes limits
  exact_target : selected.target =
    .streaming original.requested.declaration.originals.law window.original evolution original.trace.stopping
  candidate_exact : selected.candidate = original.requested.declaration.originals.candidate
  estimand_exact : selected.estimand = original.requested.declaration.originals.estimand
  method_exact : selected.method = original.requested.declaration.originals.method
  output_exact : selected.outputType = original.requested.declaration.originals.outputType
  sequential_program : original.requested.declaration.originals.kind = .sequentialEvaluation
  window_order : window.opensAt ≤ window.closesAt
  preregistered : original.requested.declaration.frozenAt ≤ window.opensAt
  cutoff_in_window : window.opensAt ≤ original.trace.decisionAt ∧ original.trace.decisionAt ≤ window.closesAt
  capacity : original.requested.declaration.slots.length ≤ window.maximumAttempts
  opened_in_window : ∀ row ∈ original.trace.rows, ∀ capture ∈ row.outcome.capture.toList,
    window.opensAt ≤ capture.openedAt

variable {selected : Request}

theorem Run.attempted_in_window (run : Run selected) :
    run.original.trace.attempted ≤ run.window.maximumAttempts := by
  have prefixScope := run.original.trace_valid.2.2.2.1
  generalize scope : run.original.trace.stopping = stopping at prefixScope
  cases stopping with
  | fixed original => exact (le_of_eq prefixScope).trans run.capacity
  | registered filtration rule warrant => exact prefixScope.trans run.capacity

structure Process (Ω : Type*) [MeasurableSpace Ω] (run : Run selected) where
  lawOriginal : SourceIndex
  exact_law : lawOriginal = run.original.requested.declaration.originals.law
  law : Measure Ω
  probability : IsProbabilityMeasure law
  filtrationOriginal : SourceIndex
  filtration : Filtration ℕ ‹MeasurableSpace Ω›
  interval : ℕ → Ω → ℝ × ℝ
  target : ℕ → ℝ
  stationary : ∀ warrant, run.evolution = .stationary warrant → ∀ time, target time = target 0

variable {Ω : Type*} [MeasurableSpace Ω] {run : Run selected}

def Process.misses (process : Process Ω run) (time : ℕ) (world : Ω) : Prop :=
  ¬ ((process.interval time world).1 ≤ process.target time ∧
    process.target time ≤ (process.interval time world).2)

def Process.TimeUniform (process : Process Ω run) : Prop :=
  Risk.Bound process.law {world | ∃ time < run.window.maximumAttempts, process.misses time world}
    (run.original.report.conditionalRiskUpper : ℝ)

structure Observation (process : Process Ω run) (time : ℕ) (world : Ω) where
  exact_attempt : time + 1 = run.original.trace.attempted
  issued : run.original.trace.issuedSlot.isSome = true
  exact_band : process.interval time world =
    ((run.original.report.band.lower : ℝ), (run.original.report.band.upper : ℝ))

theorem Observation.time_in_window {process : Process Ω run} {time : ℕ} {world : Ω}
    (observed : Observation process time world) : time < run.window.maximumAttempts := by
  have limit := run.attempted_in_window
  have actual := observed.exact_attempt
  omega

structure Fixed (process : Process Ω run) where
  originalRule : SourceIndex
  exact_rule : run.original.trace.stopping = .fixed originalRule
  time : ℕ
  world : Ω
  observation : Observation process time world
  coverage : Risk.Bound process.law {world | process.misses time world}
    (run.original.report.conditionalRiskUpper : ℝ)

structure Registered (process : Process Ω run) where
  rule : SourceIndex
  timeUniformWarrant : SourceIndex
  exact_rule : run.original.trace.stopping = .registered process.filtrationOriginal rule timeUniformWarrant
  time : Ω → ℕ
  lawful : IsStoppingTime process.filtration time
  horizon : ∀ world, time world < run.window.maximumAttempts
  observedWorld : Ω
  observation : Observation process (time observedWorld) observedWorld
  coverage : process.TimeUniform

theorem Registered.failure_at_selected_stop {process : Process Ω run} (stopping : Registered process) :
    Risk.Bound process.law {world | process.misses (stopping.time world) world}
      (run.original.report.conditionalRiskUpper : ℝ) := by
  letI := process.probability
  have within : {world | process.misses (stopping.time world) world} ⊆
      {world | ∃ time < run.window.maximumAttempts, process.misses time world} := by
    intro world missed
    exact ⟨stopping.time world, stopping.horizon world, missed⟩
  exact ⟨(measureReal_mono within).trans stopping.coverage.bound⟩

theorem Fixed.cannot_supply_registered_rule {process : Process Ω run} (fixed : Fixed process)
    (registered : Registered process) : False := by
  have same := fixed.exact_rule.symm.trans registered.exact_rule
  cases same

open GeoLean.Statistics.PredictableSequenceSource

/-- A predictable-variance predecessor must conserve the mathematical law,
filtration, target, numerical construction, and allocated risk. -/
structure PredictableLink {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (process : Process Ω run) {declared : Declaration} (meaning : Interpretation (Ω := Ω) declared) where
  law_original : declared.originals.law = process.lawOriginal
  filtration_original : declared.originals.filtration = process.filtrationOriginal
  law : process.law = meaning.law
  filtration : process.filtration = meaning.filtration
  output : selected.outputType = declared.claim.outputType
  risk : run.original.report.conditionalRiskUpper = declared.claim.risk
  target : ∀ time, process.target time = meaning.mean.value
  interval : ∀ time world, process.interval time world =
    ((declared.claim.estimate meaning.numerical time world).value - (declared.claim.radius time : ℝ),
      (declared.claim.estimate meaning.numerical time world).value + (declared.claim.radius time : ℝ))

theorem PredictableLink.transfer_time_uniform {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {process : Process Ω run} {declared : Declaration} {packet : Packet}
    (certificate : Certificate declared packet) (goal : declared.goal = .allTimes)
    {meaning : Interpretation (Ω := Ω) declared} (link : PredictableLink process meaning) :
    process.TimeUniform := by
  letI := meaning.probability
  have predecessor := certificate.all_times goal meaning
  have within : {world | ∃ time < run.window.maximumAttempts, process.misses time world} ⊆
      {world | ∃ time, meaning.misses time world} := by
    rintro world ⟨time, _, missed⟩
    refine ⟨time, ?_⟩
    simpa only [Process.misses, Interpretation.misses, link.interval, link.target] using missed
  unfold Process.TimeUniform
  rw [link.law, link.risk, ← certificate.risk_exact]
  exact ⟨(measureReal_mono within).trans predecessor⟩

#print axioms Run.attempted_in_window
#print axioms Observation.time_in_window
#print axioms Registered.failure_at_selected_stop
#print axioms Fixed.cannot_supply_registered_rule
#print axioms PredictableLink.transfer_time_uniform

end GeoLean.Statistics.StreamingTarget

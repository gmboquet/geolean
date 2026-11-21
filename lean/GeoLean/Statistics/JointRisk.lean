import GeoLean.Statistics.AdaptiveComposition

/-! All five failure channels live on the same probability space. Selection
may depend on the observed world, and declining to select a branch is an
explicit failure. The calibrated branches each require a time-uniform bound. -/
namespace GeoLean.Statistics.JointRisk

open MeasureTheory ProbabilityTheory
open scoped BigOperators
open JointCalibration AdaptiveComposition

inductive Channel where
  | numerical | sampling | execution | calibration | selection
  deriving DecidableEq, Fintype

structure Plan (Ω ι : Type*) [MeasurableSpace Ω] where
  numerical : Event Ω
  sampling : Event Ω
  execution : Event Ω
  family : ι → ℕ → Event Ω
  time : ι → Ω → ℕ
  timeFibers : ∀ i n, MeasurableSet {ω | time i ω = n}
  choose : Ω → Option ι
  choiceFibers : ∀ i, MeasurableSet {ω | choose ω = i}

/-- At refusal the calibration check is vacuous. The separate selection
channel records the refusal even on worlds where all other channels pass. -/
def Plan.calibrated {Ω ι : Type*} [MeasurableSpace Ω] (plan : Plan Ω ι) : Option ι → Event Ω
  | none => ⟨Set.univ, MeasurableSet.univ⟩
  | some i => stop (plan.family i) (plan.time i) (plan.timeFibers i)

def Plan.selectedCalibration {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (plan : Plan Ω ι) : Event Ω := select plan.calibrated plan.choose plan.choiceFibers

def Plan.selection {Ω ι : Type*} [MeasurableSpace Ω] (plan : Plan Ω ι) : Event Ω :=
  ⟨{ω | plan.choose ω = none}ᶜ, (plan.choiceFibers none).compl⟩

def Plan.event {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (plan : Plan Ω ι) : Channel → Event Ω
  | .numerical => plan.numerical
  | .sampling => plan.sampling
  | .execution => plan.execution
  | .calibration => plan.selectedCalibration
  | .selection => plan.selection

def Plan.success {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (plan : Plan Ω ι) : Set Ω :=
  ⋂ channel, (plan.event channel).good

theorem Plan.measurable_success {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (plan : Plan Ω ι) : MeasurableSet plan.success :=
  MeasurableSet.iInter fun channel => (plan.event channel).measurable

theorem Plan.refused_outside_success {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (plan : Plan Ω ι) {ω : Ω} (refused : plan.choose ω = none) : ω ∉ plan.success := by
  intro good
  exact (Set.mem_iInter.mp good Channel.selection) refused

structure Budget (ι : Type*) where
  numerical : ℝ
  sampling : ℝ
  execution : ℝ
  calibration : ι → ℝ
  selection : ℝ

noncomputable def Budget.risk {ι : Type*} [Fintype ι] (budget : Budget ι) : Channel → ℝ
  | .numerical => budget.numerical
  | .sampling => budget.sampling
  | .execution => budget.execution
  | .calibration => min 1 (∑ i, budget.calibration i)
  | .selection => budget.selection

noncomputable def Budget.total {ι : Type*} [Fintype ι] (budget : Budget ι) : ℝ :=
  ∑ channel, budget.risk channel

structure Evidence {Ω ι : Type*} [MeasurableSpace Ω] (law : Law Ω)
    (plan : Plan Ω ι) (budget : Budget ι) : Prop where
  numerical : Risk.Bound law.measure plan.numerical.bad budget.numerical
  sampling : Risk.Bound law.measure plan.sampling.bad budget.sampling
  execution : Risk.Bound law.measure plan.execution.bad budget.execution
  calibration : ∀ i, Risk.Bound law.measure {ω | ∃ n, ω ∈ (plan.family i n).bad} (budget.calibration i)
  selection : Risk.Bound law.measure {ω | plan.choose ω = none} budget.selection

theorem selected_calibration_budget {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (law : Law Ω) (plan : Plan Ω ι) (risk : ι → ℝ)
    (uniform : ∀ i, Risk.Bound law.measure {ω | ∃ n, ω ∈ (plan.family i n).bad} (risk i)) :
    Risk.Bound law.measure plan.selectedCalibration.bad (min 1 (∑ i, risk i)) := by
  letI := law.isProbability
  have inclusion : plan.selectedCalibration.bad ⊆ ⋃ i, {ω | ∃ n, ω ∈ (plan.family i n).bad} := by
    intro ω failure
    change ω ∉ (plan.calibrated (plan.choose ω)).good at failure
    cases choice : plan.choose ω with
    | none => simp [choice, Plan.calibrated] at failure
    | some i =>
      rw [choice] at failure
      exact Set.mem_iUnion.mpr ⟨i, plan.time i ω, failure⟩
  exact ⟨(measureReal_mono inclusion).trans (Risk.finite_union law.measure _ risk uniform).bound⟩

theorem evidence_on_same_law {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {law : Law Ω} {plan : Plan Ω ι} {budget : Budget ι} (evidence : Evidence law plan budget) :
    ∀ channel, Risk.Bound law.measure (plan.event channel).bad (budget.risk channel)
  | .numerical => evidence.numerical
  | .sampling => evidence.sampling
  | .execution => evidence.execution
  | .calibration => selected_calibration_budget law plan budget.calibration evidence.calibration
  | .selection => by
    simpa [Plan.event, Plan.selection, Event.bad, Budget.risk] using evidence.selection

theorem failure_budget {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {law : Law Ω} {plan : Plan Ω ι} {budget : Budget ι} (evidence : Evidence law plan budget) :
    Risk.Bound law.measure plan.successᶜ (min 1 budget.total) := by
  letI := law.isProbability
  simpa [Plan.success, Budget.total, Event.bad, Set.compl_iInter] using
    Risk.finite_union law.measure (fun channel => (plan.event channel).bad) budget.risk
      (evidence_on_same_law evidence)

theorem coverage {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {law : Law Ω} {plan : Plan Ω ι} {budget : Budget ι} (evidence : Evidence law plan budget) :
    1 - min 1 budget.total ≤ law.measure.real plan.success := by
  letI := law.isProbability
  have partition := measureReal_add_measureReal_compl (μ := law.measure) plan.measurable_success
  rw [measureReal_univ_eq_one] at partition
  linarith [(failure_budget evidence).bound]

#print axioms Plan.refused_outside_success
#print axioms selected_calibration_budget
#print axioms evidence_on_same_law
#print axioms failure_budget
#print axioms coverage

end GeoLean.Statistics.JointRisk

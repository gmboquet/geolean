import GeoLean.Statistics.StatisticalProgram
import GeoLean.Statistics.DependentRiskSource
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Process.Stopping

/-! Weighted complete-trace enclosures and separately witnessed probability. -/
namespace GeoLean.Statistics.StatisticalProgram

open GeoLean.General (SourceIndex)
open GeoLean.Scientific.Measures (Value)
open GeoLean.Statistics.JointProxyInference (Band)
open MeasureTheory ProbabilityTheory

def Trace.weightedBand (trace : Trace) : Band :=
  ⟨(trace.rows.map (fun row => row.slot.weight * row.band.lower)).sum,
    (trace.rows.map (fun row => row.slot.weight * row.band.upper)).sum⟩

def Trace.weightedValue (trace : Trace) (values : Row → ℝ) : ℝ :=
  (trace.rows.map (fun row => (row.slot.weight : ℝ) * values row)).sum

theorem weighted_sum_enclosure {Entry : Type*} (entries : List Entry) (weight : Entry → ℚ)
    (band : Entry → Band) (values : Entry → ℝ)
    (admitted : ∀ entry ∈ entries, 0 ≤ weight entry ∧ (band entry).Contains (values entry)) :
    (((entries.map (fun entry => weight entry * (band entry).lower)).sum : ℚ) : ℝ) ≤
      (entries.map (fun entry => (weight entry : ℝ) * values entry)).sum ∧
    (entries.map (fun entry => (weight entry : ℝ) * values entry)).sum ≤
      (((entries.map (fun entry => weight entry * (band entry).upper)).sum : ℚ) : ℝ) := by
  induction entries with
  | nil => simp
  | cons entry rest remaining =>
    have current := admitted entry List.mem_cons_self
    have nonnegative : 0 ≤ (weight entry : ℝ) := by exact_mod_cast current.1
    have tail := remaining (fun other present => admitted other (List.mem_cons_of_mem _ present))
    simp only [List.map_cons, List.sum_cons, Rat.cast_add, Rat.cast_mul]
    exact ⟨add_le_add (mul_le_mul_of_nonneg_left current.2.1 nonnegative) tail.1,
      add_le_add (mul_le_mul_of_nonneg_left current.2.2 nonnegative) tail.2⟩

theorem Trace.weighted_enclosure {selected : Declaration} {trace : Trace}
    (plan : selected.Valid) (complete : trace.Valid selected) (values : Row → ℝ)
    (each : ∀ row ∈ trace.rows, row.band.Contains (values row)) :
    trace.weightedBand.Contains (trace.weightedValue values) := by
  apply weighted_sum_enclosure trace.rows (fun row => row.slot.weight) Row.band values
  intro row retained
  have enrolled : row.slot ∈ selected.slots := by
    rw [← complete.2.2.1]
    exact List.mem_map.mpr ⟨row, retained, rfl⟩
  exact ⟨(plan.2.2.2.2.2.1 row.slot enrolled).2.2.1, each row retained⟩

inductive StoppingEvidence {Ω : Type*} [MeasurableSpace Ω] : Stopping → ℕ → Type _
  | fixed (original : SourceIndex) (attempted : ℕ) : StoppingEvidence (.fixed original) attempted
  | registered (filtrationOriginal rule warrant : SourceIndex) (attempted : ℕ)
      (information : Filtration ℕ ‹MeasurableSpace Ω›) (stop : Ω → ℕ) (world : Ω)
      (lawful : IsStoppingTime information stop) (exact_observed : stop world = attempted) :
      StoppingEvidence (.registered filtrationOriginal rule warrant) attempted

structure Interpretation (Ω : Type*) [MeasurableSpace Ω] (selected : Declaration) (trace : Trace)
    (risk : DependentRiskSource.Declaration) where
  originals : Scope
  exact_scope : originals = selected.originals
  exact_law : risk.law = selected.originals.law
  jointRisk : DependentRiskSource.Interpretation (Ω := Ω) risk
  draw : SourceIndex → ℕ → Ω → ℝ
  measurable_draw : ∀ root ordinal, Measurable (draw root ordinal)
  independent : ∀ original, selected.dependence = .independent original →
    iIndepFun (fun index : Fin trace.rows.length => draw trace.rows[index].streamOrigin trace.rows[index].slot.drawOrdinal)
      jointRisk.law
  stopping : StoppingEvidence (Ω := Ω) trace.stopping trace.attempted
  transform : Slot → ℝ → Value selected.originals.outputType ℝ
  estimand : Ω → Value selected.originals.outputType ℝ
  registered_estimand : ∀ ω, ω ∉ DependentRiskSource.eventUnion jointRisk.event risk.uses →
    (estimand ω).value =
      trace.weightedValue (fun row => (transform row.slot (draw row.streamOrigin row.slot.drawOrdinal ω)).value)
  enclosure : ∀ row ∈ trace.rows, ∀ ω, ω ∉ DependentRiskSource.eventUnion jointRisk.event risk.uses →
    row.band.Contains (transform row.slot (draw row.streamOrigin row.slot.drawOrdinal ω)).value

theorem Interpretation.shared_draw_value {Ω : Type*} [MeasurableSpace Ω] {selected : Declaration}
    {trace : Trace} {risk : DependentRiskSource.Declaration} (meaning : Interpretation Ω selected trace risk)
    {first second : Row} (source : first.streamOrigin = second.streamOrigin)
    (ordinal : first.slot.drawOrdinal = second.slot.drawOrdinal) (ω : Ω) :
    meaning.draw first.streamOrigin first.slot.drawOrdinal ω = meaning.draw second.streamOrigin second.slot.drawOrdinal ω :=
  congrArg₂ (fun origin index => meaning.draw origin index ω) source ordinal

theorem Interpretation.conditional_failure_bound {Ω : Type*} [MeasurableSpace Ω] {selected : Declaration}
    {trace : Trace} {risk : DependentRiskSource.Declaration} (meaning : Interpretation Ω selected trace risk)
    (plan : selected.Valid) (complete : trace.Valid selected) (validRisk : risk.Valid) :
    Risk.Bound meaning.jointRisk.law {ω | ¬ trace.weightedBand.Contains (meaning.estimand ω).value}
      (risk.total : ℝ) := by
  letI := meaning.jointRisk.probability
  have within : {ω | ¬ trace.weightedBand.Contains (meaning.estimand ω).value} ⊆
      DependentRiskSource.eventUnion meaning.jointRisk.event risk.uses := by
    intro ω misses
    by_contra outside
    apply misses
    rw [meaning.registered_estimand ω outside]
    exact trace.weighted_enclosure plan complete _ (fun row enrolled => meaning.enclosure row enrolled ω outside)
  exact ⟨(measureReal_mono within).trans (risk.dependent_union validRisk meaning.jointRisk).bound⟩

#print axioms weighted_sum_enclosure
#print axioms Trace.weighted_enclosure
#print axioms Interpretation.shared_draw_value
#print axioms Interpretation.conditional_failure_bound

end GeoLean.Statistics.StatisticalProgram

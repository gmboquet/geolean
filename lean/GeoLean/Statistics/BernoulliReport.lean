import GeoLean.RecordedRun

/-! Exact arithmetic for sealed fixed-count Bernoulli reports. The report
calculation takes the model coefficient and procedure parameters as inputs.
The sampling origin and process authentication are separate premises. -/
namespace GeoLean.Statistics.BernoulliReport

open scoped BigOperators
open GeoLean.RecordedRun

structure Parameters where
  count : Nat
  lower : ℚ
  upper : ℚ
  numerical : ℚ
  radius : ℚ
  deriving DecidableEq

structure Draw where
  index : Nat
  entry : Entry

structure Report where
  sealed : Bool
  draws : List Draw
  lower : ℚ
  upper : ℚ

def EntryValid (coefficient : ℚ) (parameters : Parameters) (entry : Entry) : Prop :=
  entry.input = cond entry.bit 1 0 ∧
  entry.lower = (if entry.fallback then parameters.lower else max parameters.lower (entry.candidate - entry.error)) ∧
  entry.upper = (if entry.fallback then parameters.upper else min parameters.upper (entry.candidate + entry.error)) ∧
  (entry.fallback = false → 0 ≤ entry.error ∧ entry.error ≤ parameters.numerical ∧
    |cond entry.bit coefficient 0 - entry.candidate| ≤ entry.error)

instance (coefficient parameters entry) : Decidable (EntryValid coefficient parameters entry) := by
  unfold EntryValid
  infer_instance

theorem EntryValid.toReal {coefficient parameters entry}
    (checked : EntryValid coefficient parameters entry) :
    Valid (coefficient : ℝ) parameters.lower parameters.upper parameters.numerical entry := by
  obtain ⟨input, lower, upper, candidate⟩ := checked
  refine ⟨input, lower, upper, fun selected => ?_⟩
  obtain ⟨nonnegative, budget, error⟩ := candidate selected
  refine ⟨by exact_mod_cast nonnegative, by exact_mod_cast budget, ?_⟩
  cases bit : entry.bit <;> simp [bit] at error <;>
    simp [GeoLean.Bernoulli.output] <;> exact_mod_cast error

def blocks (draws : List Draw) (index : Fin draws.length) : Block :=
  ⟨1, draws[index].entry⟩

def lowerBound (parameters : Parameters) (draws : List Draw) : ℚ :=
  (∑ index : Fin draws.length, (blocks draws index).entry.lower) / parameters.count - parameters.radius

def upperBound (parameters : Parameters) (draws : List Draw) : ℚ :=
  (∑ index : Fin draws.length, (blocks draws index).entry.upper) / parameters.count + parameters.radius

def Conditions (coefficient : ℚ) (parameters : Parameters) (report : Report) : Prop :=
  report.sealed = true ∧
  0 < parameters.count ∧
  report.draws.map Draw.index = List.range parameters.count ∧
  parameters.lower ≤ 0 ∧ 0 ≤ parameters.upper ∧
  parameters.lower ≤ coefficient ∧ coefficient ≤ parameters.upper ∧
  0 ≤ parameters.numerical ∧ 0 ≤ parameters.radius ∧
  (∀ draw ∈ report.draws, EntryValid coefficient parameters draw.entry) ∧
  report.lower = lowerBound parameters report.draws ∧
  report.upper = upperBound parameters report.draws

instance (coefficient parameters report) : Decidable (Conditions coefficient parameters report) := by
  unfold Conditions
  infer_instance

def check (coefficient : ℚ) (parameters : Parameters) (report : Report) : Bool :=
  decide (Conditions coefficient parameters report)

theorem check_iff {coefficient parameters report} :
    check coefficient parameters report = true ↔ Conditions coefficient parameters report := by
  simp [check]

theorem checked_count {coefficient parameters report} (checked : Conditions coefficient parameters report) :
    (∑ index : Fin report.draws.length, (blocks report.draws index).count) = parameters.count := by
  obtain ⟨_, _, order, _⟩ := checked
  have count := congrArg List.length order
  simpa [blocks] using count

theorem checked_entries {coefficient parameters report} (checked : Conditions coefficient parameters report) :
    ∀ index, Valid (coefficient : ℝ) parameters.lower parameters.upper parameters.numerical
      (blocks report.draws index).entry := by
  intro index
  obtain ⟨_, _, _, _, _, _, _, _, _, entries, _⟩ := checked
  exact (entries _ (List.getElem_mem index.isLt)).toReal

theorem checked_support {coefficient parameters report} (checked : Conditions coefficient parameters report)
    (bit : Bool) :
    (parameters.lower : ℝ) ≤ GeoLean.Bernoulli.output (coefficient : ℝ) bit ∧
      GeoLean.Bernoulli.output (coefficient : ℝ) bit ≤ (parameters.upper : ℝ) := by
  obtain ⟨_, _, _, lowZero, highZero, lowCoefficient, highCoefficient, _⟩ := checked
  cases bit
  · change (parameters.lower : ℝ) ≤ 0 ∧ 0 ≤ (parameters.upper : ℝ)
    exact ⟨by exact_mod_cast lowZero, by exact_mod_cast highZero⟩
  · change (parameters.lower : ℝ) ≤ (coefficient : ℝ) ∧ (coefficient : ℝ) ≤ (parameters.upper : ℝ)
    exact ⟨by exact_mod_cast lowCoefficient, by exact_mod_cast highCoefficient⟩

/-- The checked rational interval equals the formal total procedure's interval
on these observations, including every fallback draw. -/
theorem checked_interval {coefficient parameters report} (checked : Conditions coefficient parameters report) :
    let count := checked_count checked
    let recorded := trace (blocks report.draws) count (coefficient : ℝ)
      parameters.lower parameters.upper parameters.numerical (checked_entries checked)
    let input := observed (blocks report.draws) count
    GeoLean.Procedure.intervalLower recorded parameters.lower parameters.radius input = (report.lower : ℝ) ∧
      GeoLean.Procedure.intervalUpper recorded parameters.upper parameters.radius input = (report.upper : ℝ) := by
  have interval := report_interval (blocks report.draws) (checked_count checked) (coefficient : ℝ)
    parameters.lower parameters.upper parameters.numerical parameters.radius (checked_entries checked)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, lower, upper⟩ := checked
  simpa [blocks, lower, upper, lowerBound, upperBound] using interval

end GeoLean.Statistics.BernoulliReport

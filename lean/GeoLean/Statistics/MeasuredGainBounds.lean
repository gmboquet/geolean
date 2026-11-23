import GeoLean.Statistics.MeasuredGainTrace
import GeoLean.Statistics.StatisticalProgramMeaning
import GeoLean.Statistics.InferenceTarget

/-! Complete paired gain, conservative missing scores and noncompensating criteria. -/
namespace GeoLean.Statistics.MeasuredGain

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.InferenceTarget (Direction)
open GeoLean.Statistics.JointProxyInference (Band)

structure Axis where
  original : SourceIndex
  direction : Direction
  minimumGain : ℚ
  deriving DecidableEq

structure ScorePlan (registered : Registration) where
  original : SourceIndex
  matches_metric : original = registered.conditions.metric
  weights : List (SourceIndex × ℚ)
  exact_roster : weights.map Prod.fst = registered.conditions.cases
  nonnegative : ∀ entry ∈ weights, 0 ≤ entry.2
  normalized : (weights.map Prod.snd).sum = 1
  primary : Axis
  positive_gain : 0 < primary.minimumGain
  regressions : List Axis
  unique_axes : ((primary :: regressions).map Axis.original).Nodup

structure Score where
  original : SourceIndex
  output : SourceIndex
  axis : SourceIndex
  band : Band
  deriving DecidableEq

def ArmAttempt.completedOutput : ArmAttempt → Option SourceIndex
  | .completed _ output => some output
  | _ => none

def Score.Valid (score : Score) (axis : Axis) (attempt : ArmAttempt) : Prop :=
  score.axis = axis.original ∧ attempt.completedOutput = some score.output ∧
    0 ≤ score.band.lower ∧ score.band.Ordered ∧ score.band.upper ≤ 1

instance (score : Score) (axis : Axis) (attempt : ArmAttempt) : Decidable (score.Valid axis attempt) := by
  unfold Score.Valid
  infer_instance

structure ScoreRow where
  attempt : BlockAttempt
  weight : ℚ
  baseline : Option Score
  candidate : Option Score
  deriving DecidableEq

def ScoreRow.Valid (row : ScoreRow) (axis : Axis) : Prop :=
  (∀ score ∈ row.baseline.toList, score.Valid axis row.attempt.baseline) ∧
    (∀ score ∈ row.candidate.toList, score.Valid axis row.attempt.candidate)

instance (row : ScoreRow) (axis : Axis) : Decidable (row.Valid axis) := by
  unfold ScoreRow.Valid
  infer_instance

def scoreBand (score : Option Score) : Band :=
  (score.map Score.band).getD ⟨0, 1⟩

def Axis.gain (axis : Axis) (baseline candidate : ℝ) : ℝ :=
  match axis.direction with
  | .maximize => candidate - baseline
  | .minimize => baseline - candidate

def ScoreRow.pairedBand (row : ScoreRow) (axis : Axis) : Band :=
  let baseline := scoreBand row.baseline
  let candidate := scoreBand row.candidate
  match axis.direction with
  | .maximize => ⟨candidate.lower - baseline.upper, candidate.upper - baseline.lower⟩
  | .minimize => ⟨baseline.lower - candidate.upper, baseline.upper - candidate.lower⟩

theorem ScoreRow.paired_enclosure (row : ScoreRow) (axis : Axis) (baseline candidate : ℝ)
    (base : (scoreBand row.baseline).Contains baseline) (trial : (scoreBand row.candidate).Contains candidate) :
    (row.pairedBand axis).Contains (axis.gain baseline candidate) := by
  cases direction : axis.direction
  · simp only [ScoreRow.pairedBand, Axis.gain, direction, Band.Contains, Rat.cast_sub]
    exact ⟨sub_le_sub base.1 trial.2, sub_le_sub base.2 trial.1⟩
  · simp only [ScoreRow.pairedBand, Axis.gain, direction, Band.Contains, Rat.cast_sub]
    exact ⟨sub_le_sub trial.1 base.2, sub_le_sub trial.2 base.1⟩

theorem ScoreRow.unavailable_baseline_uses_fallback (row : ScoreRow) (axis : Axis) (valid : row.Valid axis)
    (noOutput : row.attempt.baseline.completedOutput = none) :
    row.baseline = none ∧ scoreBand row.baseline = ⟨0, 1⟩ := by
  cases observed : row.baseline with
  | none => exact ⟨rfl, rfl⟩
  | some score =>
    have checked := (valid.1 score (by simp [observed])).2.1
    rw [noOutput] at checked
    cases checked

theorem ScoreRow.unavailable_candidate_uses_fallback (row : ScoreRow) (axis : Axis) (valid : row.Valid axis)
    (noOutput : row.attempt.candidate.completedOutput = none) :
    row.candidate = none ∧ scoreBand row.candidate = ⟨0, 1⟩ := by
  cases observed : row.candidate with
  | none => exact ⟨rfl, rfl⟩
  | some score =>
    have checked := (valid.2 score (by simp [observed])).2.1
    rw [noOutput] at checked
    cases checked

variable {registered : Registration} {pair : Pair} {link : ReservationLink registered}

structure AxisReport (plan : ScorePlan registered) (trace : CompleteTrace pair link) where
  axis : Axis
  rows : List ScoreRow
  exact_attempts : rows.map ScoreRow.attempt = trace.attempts
  exact_weights : rows.map (fun row => (row.attempt.block.original, row.weight)) = plan.weights
  valid_scores : ∀ row ∈ rows, row.Valid axis

variable {plan : ScorePlan registered} {trace : CompleteTrace pair link}

def weightedPairedBand (axis : Axis) (rows : List ScoreRow) : Band :=
  ⟨(rows.map fun row => row.weight * (row.pairedBand axis).lower).sum,
    (rows.map fun row => row.weight * (row.pairedBand axis).upper).sum⟩

def AxisReport.band (report : AxisReport plan trace) : Band :=
  weightedPairedBand report.axis report.rows

def AxisReport.measuredGain (report : AxisReport plan trace) (baseline candidate : BlockAttempt → ℝ) : ℝ :=
  (report.rows.map fun row => (row.weight : ℝ) *
    report.axis.gain (baseline row.attempt) (candidate row.attempt)).sum

theorem AxisReport.retains_normalized_weight (report : AxisReport plan trace) :
    (report.rows.map ScoreRow.weight).sum = 1 := by
  rw [← plan.normalized, ← report.exact_weights, List.map_map]
  rfl

theorem AxisReport.encloses_measured_gain (report : AxisReport plan trace)
    (baseline candidate : BlockAttempt → ℝ)
    (scores : ∀ row ∈ report.rows, (scoreBand row.baseline).Contains (baseline row.attempt) ∧
      (scoreBand row.candidate).Contains (candidate row.attempt)) :
    report.band.Contains (report.measuredGain baseline candidate) := by
  apply StatisticalProgram.weighted_sum_enclosure report.rows ScoreRow.weight (fun row => row.pairedBand report.axis)
  intro row retained
  have selected : (row.attempt.block.original, row.weight) ∈ plan.weights := by
    rw [← report.exact_weights]
    exact List.mem_map.mpr ⟨row, retained, rfl⟩
  have actual := scores row retained
  exact ⟨plan.nonnegative _ selected, row.paired_enclosure report.axis _ _ actual.1 actual.2⟩

inductive Verdict where
  | met
  | adverse
  | unresolved
  deriving DecidableEq, Repr

def compareBand (axis : Axis) (band : Band) : Verdict :=
  if band.upper < axis.minimumGain then .adverse
  else if axis.minimumGain ≤ band.lower then .met
  else .unresolved

def AxisReport.verdict (report : AxisReport plan trace) : Verdict :=
  compareBand report.axis report.band

theorem AxisReport.met_implies_lower_threshold (report : AxisReport plan trace) (passed : report.verdict = .met) :
    report.axis.minimumGain ≤ report.band.lower := by
  unfold AxisReport.verdict compareBand at passed
  split at passed
  · cases passed
  · split at passed
    · assumption
    · cases passed

theorem AxisReport.adverse_implies_upper_failure (report : AxisReport plan trace) (failed : report.verdict = .adverse) :
    report.band.upper < report.axis.minimumGain := by
  unfold AxisReport.verdict compareBand at failed
  split at failed
  · assumption
  · split at failed <;> cases failed

structure Results (plan : ScorePlan registered) (trace : CompleteTrace pair link) where
  primary : AxisReport plan trace
  regressions : List (AxisReport plan trace)
  exact_primary : primary.axis = plan.primary
  exact_regressions : regressions.map AxisReport.axis = plan.regressions

def Results.axes (results : Results plan trace) : List (AxisReport plan trace) :=
  results.primary :: results.regressions

def compareAxes (verdicts : List Verdict) : Verdict :=
  if verdicts.any (fun axis => decide (axis = .adverse)) then .adverse
  else if verdicts.all (fun axis => decide (axis = .met)) then .met
  else .unresolved

def Results.verdict (results : Results plan trace) : Verdict :=
  compareAxes (results.axes.map AxisReport.verdict)

theorem Results.all_required_axes_meet (results : Results plan trace) (passed : results.verdict = .met) :
    ∀ report ∈ results.axes, report.axis.minimumGain ≤ report.band.lower := by
  unfold Results.verdict compareAxes at passed
  split at passed
  · cases passed
  · split at passed
    next all =>
      intro report retained
      exact report.met_implies_lower_threshold (of_decide_eq_true (List.all_eq_true.mp all report.verdict (List.mem_map.mpr ⟨report, retained, rfl⟩)))
    next => cases passed

theorem Results.met_has_positive_primary (results : Results plan trace) (passed : results.verdict = .met) :
    0 < results.primary.band.lower := by
  have threshold := results.all_required_axes_meet passed results.primary List.mem_cons_self
  rw [results.exact_primary] at threshold
  exact plan.positive_gain.trans_le threshold

#print axioms ScoreRow.paired_enclosure
#print axioms ScoreRow.unavailable_baseline_uses_fallback
#print axioms ScoreRow.unavailable_candidate_uses_fallback
#print axioms AxisReport.retains_normalized_weight
#print axioms AxisReport.encloses_measured_gain
#print axioms AxisReport.adverse_implies_upper_failure
#print axioms Results.all_required_axes_meet
#print axioms Results.met_has_positive_primary

end GeoLean.Statistics.MeasuredGain

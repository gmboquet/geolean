import GeoLean.Statistics.InferenceTarget

/-! Whole-domain optimization gaps and feasible adverse comparisons. -/
namespace GeoLean.Statistics.OptimizationTarget

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.InferenceTarget (Request Direction)
open GeoLean.Statistics.JointProxyInference (Band)

structure Plan (Domain : Type*) (selected : Request) where
  feasibleOriginal : SourceIndex
  objectiveOriginal : SourceIndex
  direction : Direction
  requestedGap : ℚ
  valid_gap : 0 ≤ requestedGap
  exact_target : selected.target = .optimization feasibleOriginal objectiveOriginal direction requestedGap
  feasible : Set Domain
  objective : Domain → ℝ

variable {Domain : Type*} {selected : Request}

def Plan.score (plan : Plan Domain selected) (point : Domain) : ℝ :=
  match plan.direction with
  | .minimize => plan.objective point
  | .maximize => -plan.objective point

variable {plan : Plan Domain selected}

structure Evaluation (plan : Plan Domain selected) where
  numericalWarrant : SourceIndex
  point : Domain
  feasible : point ∈ plan.feasible
  computed : ℚ
  numericalError : ℚ
  enclosed : |plan.score point - (computed : ℝ)| ≤ (numericalError : ℝ)

def Evaluation.band (point : Evaluation plan) : Band :=
  ⟨point.computed - point.numericalError, point.computed + point.numericalError⟩

theorem Evaluation.score_enclosed (point : Evaluation plan) : point.band.Contains (plan.score point.point) := by
  obtain ⟨left, right⟩ := abs_le.mp point.enclosed
  simp only [Band.Contains, Evaluation.band, Rat.cast_sub, Rat.cast_add]
  constructor <;> linarith

structure GlobalBound (plan : Plan Domain selected) where
  original : SourceIndex
  lowerEstimate : ℚ
  searchError : ℚ
  error_nonnegative : 0 ≤ searchError
  whole_domain : ∀ point ∈ plan.feasible, ((lowerEstimate - searchError : ℚ) : ℝ) ≤ plan.score point

def GlobalBound.lower (bound : GlobalBound plan) : ℚ := bound.lowerEstimate - bound.searchError

structure Report (plan : Plan Domain selected) where
  termination : SourceIndex
  candidate : Evaluation plan
  global : Option (GlobalBound plan)
  peer : Option (Evaluation plan)

def Report.gapUpper (report : Report plan) (globalBound : GlobalBound plan) : ℚ :=
  report.candidate.band.upper - globalBound.lower

def Report.peerGapLower (report : Report plan) (peer : Evaluation plan) : ℚ :=
  report.candidate.band.lower - peer.band.upper

theorem Report.global_gap_bound (report : Report plan) (globalBound : GlobalBound plan)
    (point : Domain) (feasible : point ∈ plan.feasible) :
    plan.score report.candidate.point - plan.score point ≤ (report.gapUpper globalBound : ℝ) := by
  calc
    _ ≤ (report.candidate.band.upper : ℝ) - (globalBound.lower : ℝ) :=
      sub_le_sub report.candidate.score_enclosed.2 (globalBound.whole_domain point feasible)
    _ = _ := by simp [Report.gapUpper]

theorem Report.feasible_peer_gap_bound (report : Report plan) (peer : Evaluation plan) :
    (report.peerGapLower peer : ℝ) ≤ plan.score report.candidate.point - plan.score peer.point := by
  rw [Report.peerGapLower, Rat.cast_sub]
  exact sub_le_sub report.candidate.score_enclosed.1 peer.score_enclosed.2

def Report.GlobalPass (report : Report plan) : Prop :=
  match report.global with
  | some bound => report.gapUpper bound ≤ plan.requestedGap
  | none => False

instance (report : Report plan) : Decidable report.GlobalPass := by
  unfold Report.GlobalPass
  split <;> infer_instance

def Report.PeerFails (report : Report plan) : Prop :=
  match report.peer with
  | some witness => plan.requestedGap < report.peerGapLower witness
  | none => False

instance (report : Report plan) : Decidable report.PeerFails := by
  unfold Report.PeerFails
  split <;> infer_instance

theorem Report.meets_on_whole_domain (report : Report plan) (passed : report.GlobalPass) :
    ∀ point ∈ plan.feasible, plan.score report.candidate.point - plan.score point ≤ (plan.requestedGap : ℝ) := by
  cases bound : report.global with
  | none => simp [Report.GlobalPass, bound] at passed
  | some witness =>
    have gap : report.gapUpper witness ≤ plan.requestedGap := by simpa [Report.GlobalPass, bound] using passed
    intro point feasible
    exact (report.global_gap_bound witness point feasible).trans (by exact_mod_cast gap)

theorem Report.adverse_has_feasible_witness (report : Report plan) (failed : report.PeerFails) :
    ∃ peer ∈ plan.feasible, (plan.requestedGap : ℝ) < plan.score report.candidate.point - plan.score peer := by
  cases peer : report.peer with
  | none => simp [Report.PeerFails, peer] at failed
  | some witness =>
    have gap : plan.requestedGap < report.peerGapLower witness := by simpa [Report.PeerFails, peer] using failed
    exact ⟨witness.point, witness.feasible, (show (plan.requestedGap : ℝ) < (report.peerGapLower witness : ℝ)
      from by exact_mod_cast gap).trans_le (report.feasible_peer_gap_bound witness)⟩

theorem Report.cannot_meet_and_fail (report : Report plan) :
    ¬ (report.GlobalPass ∧ report.PeerFails) := by
  rintro ⟨passed, failed⟩
  obtain ⟨peer, feasible, beyond⟩ := report.adverse_has_feasible_witness failed
  exact (not_lt_of_ge (report.meets_on_whole_domain passed peer feasible)) beyond

inductive Assessment (report : Report plan) where
  | met (proof : ∀ point ∈ plan.feasible,
      plan.score report.candidate.point - plan.score point ≤ (plan.requestedGap : ℝ))
  | adverse (proof : ∃ peer ∈ plan.feasible,
      (plan.requestedGap : ℝ) < plan.score report.candidate.point - plan.score peer)
  | unresolved

def assess (report : Report plan) : Assessment report :=
  if passed : report.GlobalPass then .met (report.meets_on_whole_domain passed)
  else if failed : report.PeerFails then .adverse (report.adverse_has_feasible_witness failed)
  else .unresolved

#print axioms Evaluation.score_enclosed
#print axioms Report.global_gap_bound
#print axioms Report.meets_on_whole_domain
#print axioms Report.adverse_has_feasible_witness
#print axioms Report.cannot_meet_and_fail

end GeoLean.Statistics.OptimizationTarget

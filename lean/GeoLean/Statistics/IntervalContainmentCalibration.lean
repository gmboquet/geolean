import GeoLean.Statistics.Conformal
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith

/-! A finite group's maximum containment score gives the least normalized
widening enclosing every measurement interval. The score-level conformal
rank bound then controls failure of whole-group containment. -/

namespace GeoLean.Statistics.IntervalContainmentCalibration

structure Target (K : Type*) [LinearOrder K] [Zero K] where
  predictionLower : K
  predictionUpper : K
  observationLower : K
  observationUpper : K
  scale : K
  prediction_order : predictionLower ≤ predictionUpper
  observation_order : observationLower ≤ observationUpper
  scale_positive : 0 < scale

section OrderedField

variable {K ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The excess needed to enclose both endpoints, normalized by the target's scale. -/
def Target.intervalContainmentScore (target : Target K) : K :=
  max 0 (max (target.predictionLower - target.observationLower)
    (target.observationUpper - target.predictionUpper)) / target.scale

def Target.widened (target : Target K) (radius : K) : Set K :=
  Set.Icc (target.predictionLower - radius * target.scale)
    (target.predictionUpper + radius * target.scale)

def Target.Covers (target : Target K) (radius : K) : Prop :=
  0 ≤ radius ∧ Set.Icc target.observationLower target.observationUpper ⊆ target.widened radius

theorem Target.covers_iff_score_le (target : Target K) (radius : K) :
    target.Covers radius ↔ target.intervalContainmentScore ≤ radius := by
  rw [Target.Covers, Target.widened, Set.Icc_subset_Icc_iff target.observation_order,
    Target.intervalContainmentScore, div_le_iff₀ target.scale_positive, max_le_iff, max_le_iff]
  constructor
  · rintro ⟨nonnegative, lower, upper⟩
    exact ⟨mul_nonneg nonnegative target.scale_positive.le,
      by linarith only [lower], by linarith only [upper]⟩
  · rintro ⟨nonnegative, lower, upper⟩
    exact ⟨nonneg_of_mul_nonneg_left nonnegative target.scale_positive,
      by linarith only [lower], by linarith only [upper]⟩

theorem Target.score_isLeast (target : Target K) :
    IsLeast {radius | target.Covers radius} target.intervalContainmentScore := by
  refine ⟨(target.covers_iff_score_le _).2 le_rfl, ?_⟩
  intro radius covers
  exact (target.covers_iff_score_le radius).1 covers

/-- A single score for the entire group, with no restriction on dependence
between its constituent target observations. -/
noncomputable def groupScore (targets : Finset ι) (nonempty : targets.Nonempty)
    (value : ι → Target K) : K :=
  (targets.image (fun i => (value i).intervalContainmentScore)).max'
    (Finset.image_nonempty.mpr nonempty)

theorem groupScore_le_iff (targets : Finset ι) (nonempty : targets.Nonempty)
    (value : ι → Target K) (radius : K) :
    groupScore targets nonempty value ≤ radius ↔ ∀ i ∈ targets, (value i).Covers radius := by
  rw [groupScore, Finset.max'_le_iff]
  constructor
  · intro upper i member
    exact ((value i).covers_iff_score_le radius).2
      (upper _ (Finset.mem_image_of_mem _ member))
  · intro covers score member
    obtain ⟨i, member, rfl⟩ := Finset.mem_image.mp member
    exact ((value i).covers_iff_score_le radius).1 (covers i member)

theorem groupScore_isLeast (targets : Finset ι) (nonempty : targets.Nonempty)
    (value : ι → Target K) :
    IsLeast {radius | ∀ i ∈ targets, (value i).Covers radius} (groupScore targets nonempty value) := by
  refine ⟨(groupScore_le_iff targets nonempty value _).1 le_rfl, ?_⟩
  intro radius covers
  exact (groupScore_le_iff targets nonempty value radius).2 covers

end OrderedField

open MeasureTheory

/-- Reuse conformal rank coverage under exchangeability of the actual group scores.
The cutoff premise witnesses a finite radius with at least `k` non-test scores
at or below it. Coverage is marginal over the joint calibration and test draw. -/
theorem simultaneous_failure_bound_of_rank {Ω ι : Type*} [MeasurableSpace Ω] {N : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (targets : Finset ι) (nonempty : targets.Nonempty) (value : Fin N → Ω → ι → Target ℝ)
    (radius : Ω → ℝ) (k : ℕ) (test : Fin N)
    (measurable : AEMeasurable (fun ω i => groupScore targets nonempty (value i ω)) μ)
    (exchangeable : Conformal.Exchangeable
      (μ.map (fun ω i => groupScore targets nonempty (value i ω))))
    (cutoff : ∀ ω, k ≤ ((Finset.univ.erase test).filter
      (fun j => groupScore targets nonempty (value j ω) ≤ radius ω)).card) :
    μ.real {ω | ¬ ∀ i ∈ targets, (value test ω i).Covers (radius ω)} ≤
      ((N - k : ℕ) : ℝ) / (N : ℝ) := by
  classical
  let scores : Ω → Fin N → ℝ := fun ω i => groupScore targets nonempty (value i ω)
  have score_measurable : AEMeasurable scores μ := measurable
  have score_exchangeable : Conformal.Exchangeable (μ.map scores) := exchangeable
  haveI : IsProbabilityMeasure (μ.map scores) := Measure.isProbabilityMeasure_map score_measurable
  have rank := Conformal.rank_coverage (μ.map scores) score_exchangeable k test
  have real_map : (μ.map scores).real (Conformal.badEvent k test) =
      μ.real {ω | k ≤ Conformal.lessCount (scores ω) test} := by
    change ((μ.map scores) (Conformal.badEvent k test)).toReal = _
    rw [Measure.map_apply_of_aemeasurable score_measurable (Conformal.measurable_badEvent k test)]
    rfl
  rw [real_map] at rank
  have failure_subset : {ω | ¬ ∀ i ∈ targets, (value test ω i).Covers (radius ω)} ⊆
      {ω | k ≤ Conformal.lessCount (scores ω) test} := by
    intro ω failure
    change ¬ ∀ i ∈ targets, (value test ω i).Covers (radius ω) at failure
    change k ≤ Conformal.lessCount (scores ω) test
    have above : radius ω < scores ω test :=
      lt_of_not_ge (fun h => failure ((groupScore_le_iff targets nonempty (value test ω) _).1 h))
    apply (cutoff ω).trans
    unfold Conformal.lessCount
    apply Finset.card_le_card
    intro j member
    have below : scores ω j ≤ radius ω := (Finset.mem_filter.mp member).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, below.trans_lt above⟩
  exact (measureReal_mono failure_subset).trans rank

end GeoLean.Statistics.IntervalContainmentCalibration

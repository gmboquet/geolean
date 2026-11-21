import GeoLean.Statistics.JointRisk
import GeoLean.Statistics.AdaptiveCompositionSource

namespace GeoLean.JointRiskFixture

open MeasureTheory ProbabilityTheory
open scoped BigOperators unitInterval
open GeoLean.Statistics
open GeoLean.Statistics.JointCalibration GeoLean.Statistics.JointRisk
open GeoLean.Statistics.AdaptiveCompositionSource

private def below (q : ℝ) : Set I := {u | (u : ℝ) ≤ q}

private theorem below_measurable (q : ℝ) : MeasurableSet (below q) :=
  measurableSet_le measurable_subtype_coe measurable_const

private theorem below_mass (q : ℝ) (nonnegative : 0 ≤ q) (small : q ≤ 1) :
    law.measure.real (below q) = q :=
  GeoLean.Statistics.UniformUnit.threshold_mass q nonnegative small

private theorem interval_mass {a b : ℝ} (lo : 0 ≤ a) (ordered : a ≤ b) (hi : b ≤ 1) :
    law.measure.real (below b \ below a) = b - a := by
  letI := law.isProbability
  have included : below a ⊆ below b := fun _ h => h.trans ordered
  rw [measureReal_diff included (below_measurable a), below_mass b (lo.trans ordered) hi,
    below_mass a lo (ordered.trans hi)]

private noncomputable def choose (u : I) : Option Bool :=
  if (u : ℝ) ≤ 1/32 then none else if (u : ℝ) ≤ 1/2 then some false else some true

private theorem refusal_set : {u | choose u = none} = below (1/32) := by
  ext u
  change choose u = none ↔ (u : ℝ) ≤ 1/32
  unfold choose
  split_ifs <;> simp_all

private theorem choice_fibers (choice : Option Bool) : MeasurableSet {u | choose u = choice} := by
  cases choice with
  | none =>
    rw [refusal_set]
    exact below_measurable _
  | some branch =>
    cases branch with
    | false =>
      have equality : {u | choose u = some false} = below (1/2) \ below (1/32) := by
        ext u
        change choose u = some false ↔ (u : ℝ) ≤ 1/2 ∧ ¬ (u : ℝ) ≤ 1/32
        unfold choose
        split_ifs <;> simp_all
      rw [equality]
      exact (below_measurable _).diff (below_measurable _)
    | true =>
      have equality : {u | choose u = some true} = (below (1/2))ᶜ := by
        ext u
        change choose u = some true ↔ ¬ (u : ℝ) ≤ 1/2
        unfold choose
        split_ifs <;> (simp_all; try linarith)
      rw [equality]
      exact (below_measurable _).compl

private noncomputable def numerical : Event I := ⟨(below (1/16))ᶜ, (below_measurable _).compl⟩

private noncomputable def plan : Plan I Bool where
  numerical := numerical
  sampling := prediction
  execution := execution
  family := calibrationSequence
  time := fun _ => stopping
  timeFibers := fun _ => stopping_fibers
  choose := choose
  choiceFibers := choice_fibers

private noncomputable def budget : Budget Bool := ⟨1/16, 1/4, 1/16, fun _ => 1/8, 1/32⟩

private theorem evidence : Evidence law plan budget where
  numerical := ⟨by
    change law.measure.real ((below (1/16))ᶜ)ᶜ ≤ 1/16
    rw [compl_compl, below_mass _ (by norm_num) (by norm_num)]⟩
  sampling := ⟨le_of_eq prediction_bad_mass⟩
  execution := ⟨le_of_eq execution_bad_mass⟩
  calibration := calibration_time_uniform
  selection := ⟨by
    change law.measure.real {u | choose u = none} ≤ 1/32
    rw [refusal_set, below_mass _ (by norm_num) (by norm_num)]⟩

theorem five_channel_coverage : 11/32 ≤ law.measure.real plan.success := by
  have paid := GeoLean.Statistics.JointRisk.coverage evidence
  have channels : (Finset.univ : Finset Channel) =
      {.numerical, .sampling, .execution, .calibration, .selection} := by decide +kernel
  have charge : budget.total = 21/32 := by
    rw [Budget.total, channels]
    simp (config := { decide := true }) [Finset.sum_insert, Budget.risk, budget]
    norm_num
  rw [charge] at paid
  norm_num at paid
  exact paid

private theorem upper_tail_mass : law.measure.real (below (7/8))ᶜ = 1/8 := by
  letI := law.isProbability
  have sums := measureReal_add_measureReal_compl (μ := law.measure) (below_measurable (7/8))
  rw [below_mass _ (by norm_num) (by norm_num), measureReal_univ_eq_one] at sums
  linarith

private theorem tails_disjoint (a : ℝ) : Disjoint (below (1/8) \ below a) (below (7/8))ᶜ := by
  refine Set.disjoint_left.mpr ?_
  intro u low high
  have lo : (u : ℝ) ≤ 1/8 := low.1
  exact high (lo.trans (by norm_num : (1/8 : ℝ) ≤ 7/8))

theorem selected_calibration_mass : law.measure.real plan.selectedCalibration.bad = 7/32 := by
  letI := law.isProbability
  have selected : plan.selectedCalibration.bad =
      (below (1/8) \ below (1/32)) ∪ (below (7/8))ᶜ := by
    ext u
    change u ∉ (plan.calibrated (choose u)).good ↔
      ((u : ℝ) ≤ 1/8 ∧ ¬ (u : ℝ) ≤ 1/32) ∨ ¬ (u : ℝ) ≤ 7/8
    by_cases early : (u : ℝ) ≤ 1/32
    · have small : (u : ℝ) ≤ 7/8 := by linarith
      rw [show choose u = none by rw [choose, if_pos early]]
      change (¬ True) ↔ _
      tauto
    · by_cases half : (u : ℝ) ≤ 1/2
      · have small : (u : ℝ) ≤ 7/8 := by linarith
        rw [show choose u = some false by rw [choose, if_neg early, if_pos half]]
        change ¬ (1/8 < (u : ℝ)) ↔ _
        rw [not_lt]
        tauto
      · have large : ¬ (u : ℝ) ≤ 1/8 := by linarith
        rw [show choose u = some true by rw [choose, if_neg early, if_neg half]]
        change ¬ ((u : ℝ) ≤ 7/8) ↔ _
        tauto
  rw [selected, measureReal_union (tails_disjoint _) (below_measurable _).compl,
    interval_mass (by norm_num) (by norm_num) (by norm_num), upper_tail_mass]
  norm_num

theorem single_branch_risk_invalid : ¬ Risk.Bound law.measure plan.selectedCalibration.bad (1/8) := by
  intro claimed
  have excessive := claimed.bound
  rw [selected_calibration_mass] at excessive
  norm_num at excessive

private noncomputable def timeFamily (n : ℕ) : Event I := calibration (decide (n ≠ 0))

theorem fixed_time_risk (n : ℕ) : law.measure.real (timeFamily n).bad = 1/8 := by
  by_cases first : n = 0
  · simpa [timeFamily, first, law] using calibration_false_bad_mass
  · simpa [timeFamily, first, law] using calibration_true_bad_mass

theorem stopped_risk :
    law.measure.real (AdaptiveComposition.stop timeFamily stopping stopping_fibers).bad = 1/4 := by
  letI := law.isProbability
  have exactEvent : (AdaptiveComposition.stop timeFamily stopping stopping_fibers).bad =
      below (1/8) ∪ (below (7/8))ᶜ := by
    ext u
    change u ∉ (timeFamily (stopping u)).good ↔ (u : ℝ) ≤ 1/8 ∨ ¬ (u : ℝ) ≤ 7/8
    by_cases half : (u : ℝ) ≤ 1/2
    · have small : (u : ℝ) ≤ 7/8 := by linarith
      rw [stopping, if_pos half]
      change ¬ (1/8 < (u : ℝ)) ↔ _
      rw [not_lt]
      tauto
    · have large : ¬ (u : ℝ) ≤ 1/8 := by linarith
      rw [stopping, if_neg half]
      change ¬ ((u : ℝ) ≤ 7/8) ↔ _
      tauto
  have disjoint : Disjoint (below (1/8)) (below (7/8))ᶜ :=
    Set.disjoint_left.mpr fun _ lo hi => hi (lo.trans (by norm_num : (1/8 : ℝ) ≤ 7/8))
  rw [exactEvent, measureReal_union disjoint (below_measurable _).compl,
    below_mass _ (by norm_num) (by norm_num), upper_tail_mass]
  norm_num

#print axioms five_channel_coverage
#print axioms selected_calibration_mass
#print axioms single_branch_risk_invalid
#print axioms fixed_time_risk
#print axioms stopped_risk

end GeoLean.JointRiskFixture

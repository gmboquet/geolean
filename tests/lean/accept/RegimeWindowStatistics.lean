import GeoLean.Dynamics.RegimeWindowStatistics

namespace GeoLean.RegimeWindowStatisticsFixture

open GeoLean.Dynamics.RegimeWindowStatistics
open GeoLean.General (SourceIndex)
open Set MeasureTheory Filter

private def clock : SourceIndex := ⟨"absolute-regime-clock", 21⟩
private def quantity : SourceIndex := ⟨"registered-response", 19⟩
private def before : Regime :=
  ⟨⟨"first-decay-law", 15⟩, -1, 1, 0, 1, 2, 1, 1, 1, 1 / 4⟩
private def after : Regime :=
  ⟨⟨"second-decay-law", 16⟩, 1, 4, 1, 4, 6, 1, 3 / 2, 2, 1 / 2⟩
private def window : Window := ⟨clock, quantity, before, after⟩
private def whole : MeanReport := ⟨5, 5 / 16, 7 / 16⟩
private def endpoint : Endpoint := ⟨clock, quantity, after.lawSource, 4, ⟨6, 1 / 4⟩⟩
private def transition : BoundaryJump :=
  ⟨1, ⟨clock, quantity, before.lawSource, 1, ⟨2, 1 / 4⟩⟩,
    ⟨clock, quantity, after.lawSource, 1, ⟨6, 1 / 2⟩⟩⟩
private def transitionReport : Band := ⟨4, 3 / 4⟩

theorem all_three_original_targets_accepted :
    (check (.mean window) (.mean window) (.mean whole) (3 / 4)).toOption.isSome = true ∧
    (check (.point endpoint) (.point endpoint) (.point ⟨6, 1 / 4⟩) (1 / 4)).toOption.isSome = true ∧
    (check (.jump transition) (.jump transition) (.jump transitionReport) (3 / 4)).toOption.isSome = true := by
  decide +kernel

private noncomputable def actual (time : ℝ) : ℝ := if time ≤ 1 then 2 else 6

private theorem plain_mean {start finish baseline : ℝ} (ordered : start < finish)
    (agrees : EqOn actual (fun _ => baseline) (Ioc start finish)) :
    IntervalIntegrable actual volume start finish ∧ integralMean actual start finish = baseline := by
  have partition : EqOn actual (fun _ => baseline) (uIoc start finish) := by
    simpa only [uIoc_of_le ordered.le] using agrees
  refine ⟨(intervalIntegrable_congr partition).2 intervalIntegrable_const, ?_⟩
  have ae : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ uIoc start finish → actual t = baseline :=
    Eventually.of_forall partition
  unfold integralMean
  rw [intervalIntegral.integral_congr_ae ae, intervalIntegral.integral_const, smul_eq_mul]
  exact mul_div_cancel_left₀ _ (sub_pos.mpr ordered).ne'

private theorem left_stats : IntervalIntegrable actual volume 0 1 ∧ integralMean actual 0 1 = 2 :=
  plain_mean (by norm_num) (fun _ member => if_pos member.2)

private theorem right_stats : IntervalIntegrable actual volume 1 4 ∧ integralMean actual 1 4 = 6 :=
  plain_mean (by norm_num) (fun _ member => if_neg (not_le.mpr member.1))

private theorem supported_constant (regime : Regime) (valid : regime.Valid)
    (integrable : IntervalIntegrable actual volume (regime.start : ℝ) (regime.finish : ℝ))
    (mean : integralMean actual (regime.start : ℝ) (regime.finish : ℝ) = (regime.center : ℝ)) :
    regime.MeanEvidence actual := by
  have initialError : |(regime.center : ℝ) - (regime.center : ℝ)| ≤
      (regime.scale : ℝ) * (regime.initialRadius : ℝ) := by
    rw [sub_self, abs_zero]
    exact mul_nonneg (by exact_mod_cast valid.2.2.2.1.le) (by exact_mod_cast valid.2.2.2.2.1)
  refine regime.with_bias valid (regime.center : ℝ) actual initialError integrable ?_
  have duration : (regime.start : ℝ) < (regime.finish : ℝ) := by exact_mod_cast valid.2.1
  have referenceMean : integralMean (regime.physicalSignal (regime.center : ℝ))
      (regime.start : ℝ) (regime.finish : ℝ) = (regime.center : ℝ) := by
    simp only [Regime.physicalSignal, Regime.elapsedSignal, sub_self, zero_mul, add_zero, integralMean,
      intervalIntegral.integral_const, smul_eq_mul]
    exact mul_div_cancel_left₀ _ (sub_pos.mpr duration).ne'
  rw [mean, referenceMean, sub_self, abs_zero]
  exact_mod_cast valid.2.2.2.2.2.2

private theorem before_evidence : before.MeanEvidence actual :=
  supported_constant before (by decide +kernel) (by norm_num [before]; exact left_stats.1)
    (by norm_num [before]; exact left_stats.2)

private theorem after_evidence : after.MeanEvidence actual :=
  supported_constant after (by decide +kernel) (by norm_num [after]; exact right_stats.1)
    (by norm_num [after]; exact right_stats.2)

theorem true_whole_mean_and_report_enclosure :
    integralMean actual 0 4 = 5 ∧
      |integralMean actual 0 4 - (whole.center : ℝ)| ≤ (whole.radius : ℝ) := by
  have composed := integralMean_adjacent (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 4)
    left_stats.1 right_stats.1
  rw [left_stats.2, right_stats.2] at composed
  have realMean : integralMean actual 0 4 = 5 := by
    norm_num [weightedMean] at composed
    exact composed
  let proof := (check (.mean window) (.mean window) (.mean whole) (3 / 4)).toOption.get
    all_three_original_targets_accepted.1
  have verified := (proof.mean_enclosure actual before_evidence after_evidence).1
  refine ⟨realMean, ?_⟩
  simpa only [window, before, after, Rat.cast_zero, Rat.cast_ofNat] using verified

theorem selected_endpoint_has_own_physical_bound :
    |actual 4 - (endpoint.report.center : ℝ)| ≤ (endpoint.report.radius : ℝ) := by
  have selectedModel : endpoint.MatchesRegime after 0 := by constructor <;> decide +kernel
  have evidence := endpoint.with_regime (by decide +kernel) selectedModel (6 : ℝ) actual
    (by norm_num [after]) (by norm_num [endpoint, after, actual, Regime.physicalSignal, Regime.elapsedSignal])
  let proof := (check (.point endpoint) (.point endpoint) (.point ⟨6, 1 / 4⟩) (1 / 4)).toOption.get
    all_three_original_targets_accepted.2.1
  have checked := proof.point_enclosure evidence
  simpa only [endpoint, Rat.cast_ofNat] using checked.1

private theorem observed_limits : transition.LimitEvidence actual 2 6 := by
  constructor
  · have eventually : (fun _ : ℝ => (2 : ℝ)) =ᶠ[nhdsWithin 1 (Iio 1)] actual := by
      filter_upwards [@self_mem_nhdsWithin ℝ _ 1 (Iio 1)] with time member
      exact (if_pos member.le).symm
    simpa only [transition, Rat.cast_one] using tendsto_const_nhds.congr' eventually
  · have eventually : (fun _ : ℝ => (6 : ℝ)) =ᶠ[nhdsWithin 1 (Ioi 1)] actual := by
      filter_upwards [@self_mem_nhdsWithin ℝ _ 1 (Ioi 1)] with time member
      exact (if_neg (not_le.mpr member)).symm
    simpa only [transition, Rat.cast_one] using tendsto_const_nhds.congr' eventually
  · norm_num [transition]
  · norm_num [transition]

theorem signed_jump_covers_the_two_actual_limits :
    |(6 : ℝ) - 2 - (transitionReport.center : ℝ)| ≤ (transitionReport.radius : ℝ) :=
  ((check (.jump transition) (.jump transition) (.jump transitionReport) (3 / 4)).toOption.get
    all_three_original_targets_accepted.2.2 |>.jump_enclosure observed_limits).1

private def reason (selected submitted : Target) (report : Output) (maximum : ℚ) : Option Failure :=
  match check selected submitted report maximum with
  | .error rejected => some rejected
  | .ok _ => none

#guard reason (.mean window) (.point endpoint) (.mean whole) (3 / 4) ==
  some .targetKindMismatch
#guard reason (.point endpoint) (.point endpoint) (.jump ⟨6, 1 / 4⟩) (1 / 4) ==
  some .targetKindMismatch
#guard reason (.mean window) (.mean window) (.mean {whole with center := 4}) (3 / 4) ==
  some .reportMismatch
#guard reason (.mean window) (.mean window) (.mean {whole with discretization := 1 / 16}) (3 / 4) ==
  some .reportMismatch
#guard reason (.mean window) (.mean {window with response := ⟨"foreign-response", 16⟩})
  (.mean whole) (3 / 4) == some .originalMismatch
#guard (let gapped := {window with after := {after with start := 2, origin := 2}}
  reason (.mean gapped) (.mean gapped) (.mean whole) (3 / 4)) ==
  some .unsupportedRegime
#guard (let stale := {window with after := {after with origin := before.origin}}
  reason (.mean stale) (.mean stale) (.mean whole) (3 / 4)) ==
  some .unsupportedRegime
#guard (let alien := {transition with after := {transition.after with response := ⟨"different-quantity", 18⟩}}
  reason (.jump alien) (.jump alien) (.jump transitionReport) (3 / 4)) ==
  some .unsupportedRegime
#guard (let shifted := {transition with after := {transition.after with time := 2}}
  reason (.jump shifted) (.jump shifted) (.jump transitionReport) (3 / 4)) ==
  some .unsupportedRegime
#guard reason (.mean window) (.mean window) (.mean whole) (1 / 2) ==
  some .accuracyExceeded
#guard reason (.jump transition) (.jump transition) (.jump {transitionReport with center := -4}) (3 / 4) ==
  some .reportMismatch

#print axioms all_three_original_targets_accepted
#print axioms true_whole_mean_and_report_enclosure
#print axioms selected_endpoint_has_own_physical_bound
#print axioms signed_jump_covers_the_two_actual_limits

end GeoLean.RegimeWindowStatisticsFixture

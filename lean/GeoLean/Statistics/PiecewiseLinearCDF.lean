import GeoLean.Statistics.LinearCDFInterpolation
import GeoLean.Statistics.RealLawQuantile

/-!
# A probability law from linearly interpolated CDF knots

The CDF is zero strictly below the first knot, affine between knots,
and one at and beyond the final knot. The exterior convention thus
allows endpoint atoms. Interior knots need strictly increasing
abscissae and nondecreasing probabilities.
-/

namespace GeoLean.Statistics.PiecewiseLinearCDF

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

/-- A knot gives a value and its nominal CDF level. -/
abbrev Knot := ℝ × ℝ

structure Valid (head : Knot) (tail : List Knot) : Prop where
  ordered : (head :: tail).Pairwise (fun a b => a.1 < b.1 ∧ a.2 ≤ b.2)
  levels : ∀ z ∈ head :: tail, 0 ≤ z.2 ∧ z.2 ≤ 1

def terminal : Knot → List Knot → Knot
  | head, [] => head
  | _, next :: rest => terminal next rest

private theorem valid_tail {a b : Knot} {rest : List Knot} (h : Valid a (b :: rest)) :
    Valid b rest :=
  ⟨(List.pairwise_cons.mp h.ordered).2, fun z hz => h.levels z (List.mem_cons_of_mem _ hz)⟩

private theorem valid_next {a b : Knot} {rest : List Knot} (h : Valid a (b :: rest)) :
    a.1 < b.1 ∧ a.2 ≤ b.2 :=
  (List.pairwise_cons.mp h.ordered).1 b (by simp)

theorem terminal_monotone {head : Knot} {tail : List Knot} (h : Valid head tail) :
    head.1 ≤ (terminal head tail).1 ∧ head.2 ≤ (terminal head tail).2 := by
  induction tail generalizing head with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons next rest ih =>
    obtain ⟨hx, hp⟩ := ih (valid_tail h)
    exact ⟨(valid_next h).1.le.trans hx, (valid_next h).2.trans hp⟩

def ramp (a b : ℝ) : StieltjesFunction where
  toFun := fun t => max 0 (min 1 ((t - a) / |b - a|))
  mono' := by
    intro s t h
    exact max_le_max_left _ (min_le_min_left _ (div_le_div_of_nonneg_right
      (sub_le_sub_right h _) (abs_nonneg _)))
  right_continuous' := by
    have h : Continuous (fun t : ℝ => max 0 (min 1 ((t - a) / |b - a|))) := by fun_prop
    exact fun t => h.continuousWithinAt

theorem ramp_below (a b t : ℝ) (ht : t ≤ a) : ramp a b t = 0 := by
  change max 0 (min 1 ((t - a) / |b - a|)) = 0
  exact max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ht) (abs_nonneg _)))

theorem ramp_above (a b t : ℝ) (hab : a < b) (ht : b ≤ t) : ramp a b t = 1 := by
  change max 0 (min 1 ((t - a) / |b - a|)) = 1
  rw [abs_of_pos (sub_pos.mpr hab), min_eq_left, max_eq_right zero_le_one]
  exact (le_div_iff₀ (sub_pos.mpr hab)).2 (by linarith)

theorem ramp_between (a b t : ℝ) (hab : a < b) (ht : t ∈ Icc a b) :
    ramp a b t = (t - a) / (b - a) := by
  change max 0 (min 1 ((t - a) / |b - a|)) = _
  rw [abs_of_pos (sub_pos.mpr hab), min_eq_right, max_eq_right]
  · exact div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hab.le)
  · exact (div_le_iff₀ (sub_pos.mpr hab)).2 (by linarith [ht.2])

private theorem stieltjes_smul_apply (c : ℝ≥0) (f : StieltjesFunction) (t : ℝ) :
    (c • f) t = (c : ℝ) * f t := rfl

attribute [local simp] stieltjes_smul_apply

private def jump (x : ℝ) : StieltjesFunction := ProbabilityTheory.cdf (Measure.dirac x)

private theorem jump_eq (x t : ℝ) : jump x t = ContinuousRankedProbabilityScore.threshold x t := by
  rw [jump, ProbabilityTheory.cdf_eq_real, ← ContinuousRankedProbabilityScore.cdf,
    ContinuousRankedProbabilityScore.cdf_dirac]

private def interpolationTail : Knot → List Knot → StieltjesFunction
  | head, [] => (1 - head.2).toNNReal • jump head.1
  | head, next :: rest =>
    (next.2 - head.2).toNNReal • ramp head.1 next.1 + interpolationTail next rest

def interpolatedCDF (head : Knot) (tail : List Knot) : StieltjesFunction :=
  head.2.toNNReal • jump head.1 + interpolationTail head tail

private theorem interpolation_tail_below {head : Knot} {tail : List Knot} (h : Valid head tail)
    {t : ℝ} (ht : t < head.1) : interpolationTail head tail t = 0 := by
  induction tail generalizing head with
  | nil =>
    simp [interpolationTail, jump_eq, ContinuousRankedProbabilityScore.threshold, not_le_of_gt ht]
  | cons next rest ih =>
    have hnext := ht.trans (valid_next h).1
    simp [interpolationTail, ramp_below _ _ _ ht.le, ih (valid_tail h) hnext]

private theorem interpolation_tail_above {head : Knot} {tail : List Knot} (h : Valid head tail)
    {t : ℝ} (ht : (terminal head tail).1 ≤ t) : interpolationTail head tail t = 1 - head.2 := by
  induction tail generalizing head with
  | nil =>
    have ht' : head.1 ≤ t := ht
    have h₁ : 0 ≤ 1 - head.2 := sub_nonneg.mpr (h.levels head (by simp)).2
    simp [interpolationTail, jump_eq, ContinuousRankedProbabilityScore.threshold, ht',
      Real.coe_toNNReal _ h₁]
  | cons next rest ih =>
    have ht' : (terminal next rest).1 ≤ t := ht
    have hn := valid_next h
    have hnext := (terminal_monotone (valid_tail h)).1.trans ht'
    simp [interpolationTail, ramp_above _ _ _ hn.1 hnext, ih (valid_tail h) ht',
      Real.coe_toNNReal _ (sub_nonneg.mpr hn.2)]

theorem cdf_below {head : Knot} {tail : List Knot} (h : Valid head tail) {t : ℝ}
    (ht : t < head.1) : interpolatedCDF head tail t = 0 := by
  simp [interpolatedCDF, jump_eq, ContinuousRankedProbabilityScore.threshold, not_le_of_gt ht,
    interpolation_tail_below h ht]

theorem cdf_above {head : Knot} {tail : List Knot} (h : Valid head tail) {t : ℝ}
    (ht : (terminal head tail).1 ≤ t) : interpolatedCDF head tail t = 1 := by
  have ht' := (terminal_monotone h).1.trans ht
  simp [interpolatedCDF, jump_eq, ContinuousRankedProbabilityScore.threshold, ht',
    interpolation_tail_above h ht, Real.coe_toNNReal _ (h.levels head (by simp)).1]

theorem cdf_segment {a b : Knot} {rest : List Knot} (h : Valid a (b :: rest)) {t : ℝ}
    (ht : t ∈ Ico a.1 b.1) :
    interpolatedCDF a (b :: rest) t = LinearCDFInterpolation.interpolate a.1 b.1 a.2 b.2 t := by
  have hn := valid_next h
  rw [show interpolatedCDF a (b :: rest) =
      a.2.toNNReal • jump a.1 +
        ((b.2 - a.2).toNNReal • ramp a.1 b.1 + interpolationTail b rest) from rfl]
  simp [jump_eq, ContinuousRankedProbabilityScore.threshold, ht.1,
    Real.coe_toNNReal _ (h.levels a (by simp)).1,
    Real.coe_toNNReal _ (sub_nonneg.mpr hn.2), interpolation_tail_below (valid_tail h) ht.2,
    ramp_between a.1 b.1 t hn.1 ⟨ht.1, ht.2.le⟩, LinearCDFInterpolation.interpolate]
  ring

theorem cdf_after_segment {a b : Knot} {rest : List Knot} (h : Valid a (b :: rest)) {t : ℝ}
    (ht : b.1 ≤ t) : interpolatedCDF a (b :: rest) t = interpolatedCDF b rest t := by
  have hn := valid_next h
  have ha : a.1 ≤ t := hn.1.le.trans ht
  simp [interpolatedCDF, interpolationTail, jump_eq, ContinuousRankedProbabilityScore.threshold, ha, ht,
    ramp_above _ _ _ hn.1 ht, Real.coe_toNNReal _ (h.levels a (by simp)).1,
    Real.coe_toNNReal _ ((valid_tail h).levels b (by simp)).1,
    Real.coe_toNNReal _ (sub_nonneg.mpr hn.2)]
  ring

theorem cdf_before_terminal_le {head : Knot} {tail : List Knot} (h : Valid head tail) {t : ℝ}
    (ht : t < (terminal head tail).1) : interpolatedCDF head tail t ≤ (terminal head tail).2 := by
  induction tail generalizing head with
  | nil => rw [cdf_below h ht]; exact (h.levels head (by simp)).1
  | cons next rest ih =>
    by_cases hb : next.1 ≤ t
    · rw [cdf_after_segment h hb]
      exact ih (valid_tail h) ht
    · have htn : t < next.1 := lt_of_not_ge hb
      have hnx := valid_next h
      have hmono := terminal_monotone (valid_tail h)
      by_cases ha : head.1 ≤ t
      · rw [cdf_segment h ⟨ha, htn⟩]
        have hr : (t - head.1) / (next.1 - head.1) ≤ 1 :=
          (div_le_iff₀ (sub_pos.mpr hnx.1)).2 (by linarith)
        have hp := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hnx.2)
        unfold LinearCDFInterpolation.interpolate
        rw [mul_div_assoc]
        exact (by linarith : head.2 + (next.2 - head.2) * ((t - head.1) / (next.1 - head.1)) ≤ next.2).trans hmono.2
      · rw [cdf_below h (lt_of_not_ge ha)]
        exact ((h.levels next (by simp)).1).trans hmono.2

def law (head : Knot) (tail : List Knot) : Measure ℝ := (interpolatedCDF head tail).measure

private theorem cdf_tendsto_bot {head : Knot} {tail : List Knot} (h : Valid head tail) :
    Tendsto (interpolatedCDF head tail) atBot (𝓝 0) :=
  tendsto_const_nhds.congr' ((eventually_lt_atBot head.1).mono fun _ hx => (cdf_below h hx).symm)

private theorem cdf_tendsto_top {head : Knot} {tail : List Knot} (h : Valid head tail) :
    Tendsto (interpolatedCDF head tail) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' ((eventually_ge_atTop (terminal head tail).1).mono fun _ hx => (cdf_above h hx).symm)

theorem law_isProbability {head : Knot} {tail : List Knot} (h : Valid head tail) :
    IsProbabilityMeasure (law head tail) :=
  (interpolatedCDF head tail).isProbabilityMeasure (cdf_tendsto_bot h) (cdf_tendsto_top h)

theorem cdf_eq_interpolated (head : Knot) (tail : List Knot) (h : Valid head tail) (t : ℝ) :
    ContinuousRankedProbabilityScore.cdf (law head tail) t = interpolatedCDF head tail t := by
  have hn : 0 ≤ interpolatedCDF head tail t := by
    let l := min (head.1 - 1) t
    have hl : l < head.1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hmono := (interpolatedCDF head tail).mono (show l ≤ t from min_le_right _ _)
    rwa [cdf_below h hl] at hmono
  rw [ContinuousRankedProbabilityScore.cdf, law, Measure.real, StieltjesFunction.measure_Iic _ (cdf_tendsto_bot h),
    sub_zero, ENNReal.toReal_ofReal hn]

theorem law_integrable_id (head : Knot) (tail : List Knot) (h : Valid head tail) :
    Integrable id (law head tail) := by
  let F := law head tail
  letI : IsProbabilityMeasure F := law_isProbability h
  let l := head.1 - 1
  let u := (terminal head tail).1
  have hl : F (Iic l) = 0 := by
    change (interpolatedCDF head tail).measure (Iic l) = _
    rw [StieltjesFunction.measure_Iic _ (cdf_tendsto_bot h), sub_zero,
      cdf_below h (show l < head.1 by dsimp [l]; linarith), ENNReal.ofReal_zero]
  have hu : F (Ioi u) = 0 := by
    have hi : F (Iic u) = 1 := by
      change (interpolatedCDF head tail).measure (Iic u) = _
      rw [StieltjesFunction.measure_Iic _ (cdf_tendsto_bot h), sub_zero, cdf_above h le_rfl,
        ENNReal.ofReal_one]
    rw [← compl_Iic, measure_compl measurableSet_Iic (by simp [hi]), hi, measure_univ, tsub_self]
  apply (integrable_const (max |l| |u|)).mono' measurable_id.aestronglyMeasurable
  have hl' : ∀ᵐ x ∂F, l < x := by
    apply mem_ae_iff.2
    change F (Ioi l)ᶜ = 0
    rwa [compl_Ioi]
  have hu' : ∀ᵐ x ∂F, x ≤ u := by
    apply mem_ae_iff.2
    change F (Iic u)ᶜ = 0
    rwa [compl_Iic]
  filter_upwards [hl', hu'] with x hx₁ hx₂
  change ‖x‖ ≤ max |l| |u|
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [neg_abs_le l, le_max_left |l| |u|],
    hx₂.trans ((le_abs_self u).trans (le_max_right _ _))⟩


theorem law_quantile_le_iff (head : Knot) (tail : List Knot) (h : Valid head tail)
    (p t : ℝ) (hp₀ : 0 < p) (hp₁ : p < 1) :
    RealLawQuantile.quantile (law head tail) p ≤ t ↔ p ≤ interpolatedCDF head tail t := by
  letI := law_isProbability h
  rw [RealLawQuantile.quantile_le_iff _ _ hp₀ hp₁, ProbabilityTheory.cdf_eq_real,
    ← ContinuousRankedProbabilityScore.cdf, cdf_eq_interpolated _ _ h]

theorem law_quantile_mem (head : Knot) (tail : List Knot) (h : Valid head tail)
    (p : ℝ) (hp₀ : 0 < p) (hp₁ : p < 1) :
    RealLawQuantile.quantile (law head tail) p ∈ Icc head.1 (terminal head tail).1 := by
  set q := RealLawQuantile.quantile (law head tail) p
  have hq : p ≤ interpolatedCDF head tail q := (law_quantile_le_iff head tail h p q hp₀ hp₁).1 le_rfl
  constructor
  · by_contra! hx
    rw [cdf_below h hx] at hq
    exact (not_le_of_gt hp₀) hq
  · exact (law_quantile_le_iff head tail h p _ hp₀ hp₁).2 (by rw [cdf_above h le_rfl]; exact hp₁.le)

theorem law_quantile_first_endpoint (head : Knot) (tail : List Knot) (h : Valid head tail)
    (p : ℝ) (hp₀ : 0 < p) (hp₁ : p < 1) (hp : p ≤ head.2) :
    RealLawQuantile.quantile (law head tail) p = head.1 := by
  have hhead : head.2 ≤ interpolatedCDF head tail head.1 := by
    cases tail with
    | nil =>
      rw [cdf_above h (show (terminal head []).1 ≤ head.1 from le_rfl)]
      exact (h.levels head (by simp)).2
    | cons next rest =>
      rw [cdf_segment h ⟨le_rfl, (valid_next h).1⟩]
      simp [LinearCDFInterpolation.interpolate]
  exact le_antisymm ((law_quantile_le_iff head tail h p _ hp₀ hp₁).2 (hp.trans hhead))
    (law_quantile_mem head tail h p hp₀ hp₁).1

theorem law_quantile_last_endpoint (head : Knot) (tail : List Knot) (h : Valid head tail)
    (p : ℝ) (hp₀ : 0 < p) (hp₁ : p < 1) (hp : (terminal head tail).2 < p) :
    RealLawQuantile.quantile (law head tail) p = (terminal head tail).1 := by
  set q := RealLawQuantile.quantile (law head tail) p
  refine le_antisymm (law_quantile_mem head tail h p hp₀ hp₁).2 ?_
  by_contra! hx
  have hq := (law_quantile_le_iff head tail h p q hp₀ hp₁).1 le_rfl
  exact (not_le_of_gt hp) (hq.trans (cdf_before_terminal_le h hx))

theorem law_quantile_first_segment (a b : Knot) (rest : List Knot) (h : Valid a (b :: rest))
    (p : ℝ) (hap : a.2 < p) (hpb : p < b.2) :
    RealLawQuantile.quantile (law a (b :: rest)) p =
      LinearCDFInterpolation.inverse a.1 b.1 a.2 b.2 p := by
  let z := LinearCDFInterpolation.inverse a.1 b.1 a.2 b.2 p
  have ht₀ : 0 < p := ((h.levels a (by simp)).1).trans_lt hap
  have ht₁ : p < 1 := hpb.trans_le (h.levels b (by simp)).2
  have hx := (valid_next h).1
  have hp := hap.trans hpb
  have hz : z ∈ Icc a.1 b.1 := LinearCDFInterpolation.inverse_mem_segment _ _ _ _ _ hx hp ⟨hap.le, hpb.le⟩
  have he : LinearCDFInterpolation.interpolate a.1 b.1 a.2 b.2 z = p :=
    LinearCDFInterpolation.interpolate_inverse _ _ _ _ _ hx hp
  have hb : LinearCDFInterpolation.interpolate a.1 b.1 a.2 b.2 b.1 = b.2 := by
    unfold LinearCDFInterpolation.interpolate
    field_simp [(sub_pos.mpr hx).ne']
    ring
  have hz' : z < b.1 := (LinearCDFInterpolation.interpolate_strictMono _ _ _ _ hx hp).lt_iff_lt.mp
    (by rw [he, hb]; exact hpb)
  have hfz : interpolatedCDF a (b :: rest) z = p := (cdf_segment h ⟨hz.1, hz'⟩).trans he
  refine le_antisymm ((law_quantile_le_iff a (b :: rest) h p z ht₀ ht₁).2 hfz.ge) ?_
  set q := RealLawQuantile.quantile (law a (b :: rest)) p
  have hq₀ : a.1 ≤ q := (law_quantile_mem a (b :: rest) h p ht₀ ht₁).1
  have hq := (law_quantile_le_iff a (b :: rest) h p q ht₀ ht₁).1 le_rfl
  by_contra! hlt
  rw [cdf_segment h ⟨hq₀, hlt.trans hz'⟩] at hq
  have hlt' := LinearCDFInterpolation.interpolate_strictMono _ _ _ _ hx hp hlt
  rw [he] at hlt'
  exact (not_le_of_gt hlt') hq

end

end GeoLean.Statistics.PiecewiseLinearCDF

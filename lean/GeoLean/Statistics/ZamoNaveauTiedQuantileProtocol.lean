import GeoLean.Statistics.ZamoNaveauCRPSQuantileTheory
import GeoLean.Statistics.QuantileKnotSelection
import GeoLean.Statistics.CompactCDFScoreError

/-!
# Zamo and Naveau (2018), Protocol 3 and Figure 6

A request is rounded to its available predecessor. Figure 6 retains
the lowest request attached to each distinct returned value and
interpolates the selected knots. With fixed knots, increasing the number
of midpoint resamples converges to the resulting reconstructed score.
-/

namespace GeoLean.Statistics.ZamoNaveauTiedQuantileProtocol

open MeasureTheory Set Filter
open ContinuousRankedProbabilityScore QuantileEnsembleCRPS
open ZamoNaveauCRPSQuantileTheory (regularLevel regularEnsemble finalRegularLevel regular_level_interior)
open scoped Topology ENNReal

noncomputable section

def returnedQuantile (F : Measure ℝ) (available : Finset ℝ) (request : ℝ) : Option ℝ :=
  (QuantileKnotSelection.predecessor available request).map (RealLawQuantile.quantile F)

theorem protocol_three_returned_quantile (F : Measure ℝ) (available : Finset ℝ) (request value : ℝ) :
    returnedQuantile F available request = some value ↔
      ∃ p ∈ available, p ≤ request ∧
        (∀ q ∈ available, q ≤ request → q ≤ p) ∧ RealLawQuantile.quantile F p = value := by
  constructor
  · intro h
    cases hprev : QuantileKnotSelection.predecessor available request with
    | none => simp [returnedQuantile, hprev] at h
    | some p =>
      obtain ⟨ha, hp, hmax⟩ := (QuantileKnotSelection.predecessor_eq_some_iff _ _ _).1 hprev
      exact ⟨p, ha, hp, hmax, by simpa [returnedQuantile, hprev] using h⟩
  · rintro ⟨p, ha, hp, hmax, hvalue⟩
    have he := (QuantileKnotSelection.predecessor_eq_some_iff available request p).2 ⟨ha, hp, hmax⟩
    simp [returnedQuantile, he, hvalue]

theorem protocol_three_missing_predecessor (F : Measure ℝ) (available : Finset ℝ) (request : ℝ) :
    returnedQuantile F available request = none ↔ ∀ x ∈ available, request < x := by
  have he : returnedQuantile F available request = none ↔
      QuantileKnotSelection.predecessor available request = none := by
    cases hprev : QuantileKnotSelection.predecessor available request <;> simp [returnedQuantile, hprev]
  exact he.trans (QuantileKnotSelection.predecessor_eq_none_iff _ _)

theorem protocol_three_missing_predecessor_probability (F : Measure ℝ) (availableCount : ℕ)
    (request : ℝ) (h₀ : 0 ≤ request) :
    (Measure.pi (fun _ : Fin availableCount => volume.restrict (Icc (0 : ℝ) 1)))
      {orders : Fin availableCount → ℝ |
        returnedQuantile F (Finset.univ.image orders) request = none} =
      (ENNReal.ofReal (1 - request)) ^ availableCount := by
  have he : {orders : Fin availableCount → ℝ |
      returnedQuantile F (Finset.univ.image orders) request = none} =
      {orders : Fin availableCount → ℝ | ∀ i, request < orders i} := by
    ext orders
    simp only [mem_setOf_eq, protocol_three_missing_predecessor, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro h i
      exact h (orders i) ⟨i, rfl⟩
    · rintro h x ⟨i, rfl⟩
      exact h i
  rw [he, QuantileKnotSelection.no_predecessor_uniform_probability _ _ h₀]

theorem protocol_three_first_midpoint_missing_probability (F : Measure ℝ) :
    ENNReal.ofReal (86 / 100 : ℝ) <
      (Measure.pi (fun _ : Fin 30 => volume.restrict (Icc (0 : ℝ) 1)))
        {orders : Fin 30 → ℝ |
          returnedQuantile F (Finset.univ.image orders) (midpoint (⟨0, by decide⟩ : Fin 100)) = none} := by
  rw [protocol_three_missing_predecessor_probability F 30 _ (midpoint_pos _).le]
  rw [← ENNReal.ofReal_pow (by norm_num [QuantileEnsembleCRPS.midpoint])]
  apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).2
  norm_num [QuantileEnsembleCRPS.midpoint]

theorem figure_six_recovered_knots (F : Measure ℝ) (available requests : Finset ℝ)
    (hAvailable : ∀ p ∈ available, 0 < p ∧ p < 1) (hne : requests.Nonempty)
    (hLevels : ∀ p ∈ requests, 0 ≤ p ∧ p ≤ 1) (returned : ℝ → ℝ)
    (hReturned : ∀ p ∈ requests, returnedQuantile F available p = some (returned p)) :
    ∃ a rest, QuantileKnotSelection.recoveredKnots requests returned = a :: rest ∧
      PiecewiseLinearCDF.Valid a rest := by
  apply QuantileKnotSelection.recovered_knots_valid requests returned hne hLevels
  intro p hp q hq hpq
  obtain ⟨u, hu, hu', humax, heU⟩ := (protocol_three_returned_quantile F available p (returned p)).1 (hReturned p hp)
  obtain ⟨v, hv, hv', hvmax, heV⟩ := (protocol_three_returned_quantile F available q (returned q)).1 (hReturned q hq)
  rw [← heU, ← heV]
  exact RealLawQuantile.quantile_mono_level F (hAvailable u hu).1 (hvmax u hu (hu'.trans hpq))
    (hAvailable v hv).2

theorem figure_six_midpoint_expected_limit (a : PiecewiseLinearCDF.Knot) (tail : List PiecewiseLinearCDF.Knot)
    (h : PiecewiseLinearCDF.Valid a tail) (G : Measure ℝ) [IsProbabilityMeasure G] (hG : Integrable id G) :
    Tendsto (fun n : ℕ =>
      ∫ y, ZamoNaveau2018CRPS.empiricalIntegral (midpointEnsemble n (PiecewiseLinearCDF.law a tail)) y ∂G)
      atTop (𝓝 (∫ y, score (PiecewiseLinearCDF.law a tail) y ∂G)) := by
  let F := PiecewiseLinearCDF.law a tail
  letI : IsProbabilityMeasure F := PiecewiseLinearCDF.law_isProbability h
  have he (n : ℕ) (y : ℝ) : ZamoNaveau2018CRPS.empiricalIntegral (midpointEnsemble n F) y =
      score (SquaredFeatureScore.ensemble (midpointEnsemble n F)) y := by
    simp only [ZamoNaveau2018CRPS.empiricalIntegral, score, ensemble_cdf]
  change Tendsto (fun n : ℕ => ∫ y, ZamoNaveau2018CRPS.empiricalIntegral (midpointEnsemble n F) y ∂G) _ _
  simp_rw [he]
  refine CompactCDFScoreError.midpoint_ensemble_expected_score_limit F G
    (PiecewiseLinearCDF.law_integrable_id a tail h) hG a.1 (PiecewiseLinearCDF.terminal a tail).1
    (PiecewiseLinearCDF.terminal_monotone h).1 ?_ ?_
  · intro t ht
    rw [show cdf F t = _ from PiecewiseLinearCDF.cdf_eq_interpolated a tail h t,
      PiecewiseLinearCDF.cdf_below h ht]
  · intro t ht
    rw [show cdf F t = _ from PiecewiseLinearCDF.cdf_eq_interpolated a tail h t,
      PiecewiseLinearCDF.cdf_above h ht.le]

theorem protocol_three_unique_quantile_score_limit (F G : Measure ℝ) [IsProbabilityMeasure G]
    (hG : Integrable id G) (available requests : Finset ℝ)
    (hAvailable : ∀ p ∈ available, 0 < p ∧ p < 1) (hne : requests.Nonempty)
    (hLevels : ∀ p ∈ requests, 0 ≤ p ∧ p ≤ 1) (returned : ℝ → ℝ)
    (hReturned : ∀ p ∈ requests, returnedQuantile F available p = some (returned p)) :
    ∃ a tail, QuantileKnotSelection.recoveredKnots requests returned = a :: tail ∧
      PiecewiseLinearCDF.Valid a tail ∧
      Tendsto (fun n : ℕ => ∫ y, ZamoNaveau2018CRPS.empiricalIntegral
        (midpointEnsemble n (PiecewiseLinearCDF.law a tail)) y ∂G)
        atTop (𝓝 (∫ y, score (PiecewiseLinearCDF.law a tail) y ∂G)) := by
  obtain ⟨a, tail, he, h⟩ := figure_six_recovered_knots F available requests hAvailable hne hLevels returned hReturned
  exact ⟨a, tail, he, h, figure_six_midpoint_expected_limit a tail h G hG⟩

theorem figure_ten_fixed_knots_positive_limit_gap
    (a : PiecewiseLinearCDF.Knot) (tail : List PiecewiseLinearCDF.Knot)
    (h : PiecewiseLinearCDF.Valid a tail) (F : Measure ℝ) [IsProbabilityMeasure F] (hF : Integrable id F)
    (hne : PiecewiseLinearCDF.law a tail ≠ F) :
    Tendsto (fun n : ℕ =>
      ∫ y, ZamoNaveau2018CRPS.empiricalIntegral (midpointEnsemble n (PiecewiseLinearCDF.law a tail)) y ∂F)
      atTop (𝓝 (∫ y, score (PiecewiseLinearCDF.law a tail) y ∂F)) ∧
      (∫ y, score F y ∂F) < ∫ y, score (PiecewiseLinearCDF.law a tail) y ∂F := by
  letI := PiecewiseLinearCDF.law_isProbability h
  exact ⟨figure_six_midpoint_expected_limit a tail h F hF,
    strict_expected_score_gap _ F (PiecewiseLinearCDF.law_integrable_id a tail h) hF hne⟩


private theorem regular_cdf_count (n : ℕ) (F : Measure ℝ) [IsProbabilityMeasure F] (t : ℝ) :
    cdf (SquaredFeatureScore.ensemble (regularEnsemble n F)) t =
      ((Finset.univ.filter fun i : Fin n => regularLevel i ≤ cdf F t).card : ℝ) / n := by
  have heq : (Finset.univ.filter fun i => regularEnsemble n F i ≤ t) =
      Finset.univ.filter (fun i : Fin n => regularLevel i ≤ cdf F t) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, regularEnsemble]
    rw [RealLawQuantile.quantile_le_iff F _ (regular_level_interior i).1 (regular_level_interior i).2,
      ProbabilityTheory.cdf_eq_real, cdf]
  rw [ensemble_cdf_count, heq]

theorem regular_resample_uniform_cdf_error (n : ℕ) (hn : 0 < n) (F : Measure ℝ)
    [IsProbabilityMeasure F] (t : ℝ) :
    |cdf (SquaredFeatureScore.ensemble (regularEnsemble n F)) t - cdf F t| ≤ 1 / (n : ℝ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let p := cdf F t
  have hp₀ : 0 ≤ p := by unfold p cdf; positivity
  have hp₁ : p ≤ 1 := measureReal_le_one
  rw [regular_cdf_count]
  change |((Finset.univ.filter fun i : Fin n => regularLevel i ≤ p).card : ℝ) / n - p| ≤ _
  by_cases htop : finalRegularLevel n ≤ p
  · have h (i : Fin n) : regularLevel i ≤ p := (min_le_right _ _).trans htop
    simp only [h, Finset.filter_true, Finset.card_univ, Fintype.card_fin, div_self hn'.ne']
    rw [abs_of_nonneg (sub_nonneg.mpr hp₁)]
    apply (le_div_iff₀ hn').2
    have htop' := (div_le_iff₀ hn').1 htop
    linarith
  · let shifted := p - 1 / (2 * (n : ℝ))
    have hs (i : Fin n) : regularLevel i ≤ p ↔ QuantileEnsembleCRPS.midpoint i ≤ shifted := by
      unfold regularLevel
      rw [min_le_iff, or_iff_left htop]
      have he : ((i.val : ℝ) + 1) / n = QuantileEnsembleCRPS.midpoint i + 1 / (2 * (n : ℝ)) := by
        unfold QuantileEnsembleCRPS.midpoint
        field_simp
        ring
      rw [he]
      exact le_sub_iff_add_le.symm
    have hfilter : (Finset.univ.filter fun i : Fin n => regularLevel i ≤ p) =
        Finset.univ.filter (fun i : Fin n => QuantileEnsembleCRPS.midpoint i ≤ shifted) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs]
    rw [hfilter]
    change |(midpointCount n shifted : ℝ) / n - p| ≤ _
    by_cases hpos : 0 ≤ shifted
    · have hu : shifted ≤ 1 := by dsimp [shifted]; linarith [show 0 ≤ 1 / (2 * (n : ℝ)) by positivity]
      obtain ⟨hl, hh⟩ := midpoint_count_bounds n hn hpos hu
      have hshift : (n : ℝ) * shifted = n * p - 1 / 2 := by dsimp [shifted]; field_simp
      rw [hshift] at hl hh
      have he : (midpointCount n shifted : ℝ) / n - p = ((midpointCount n shifted : ℝ) - n * p) / n := by
        field_simp
      rw [he, abs_div, abs_of_pos hn', div_le_iff₀ hn', abs_le]
      rw [div_mul_cancel₀ _ hn'.ne']
      constructor <;> linarith
    · have hz (i : Fin n) : ¬QuantileEnsembleCRPS.midpoint i ≤ shifted :=
        not_le_of_gt ((lt_of_not_ge hpos).trans (midpoint_pos i))
      have hp : p ≤ 1 / (n : ℝ) := by
        have hlt := lt_of_not_ge hpos
        dsimp [shifted] at hlt
        have hhalf : (1 : ℝ) / (2 * (n : ℝ)) ≤ 1 / (n : ℝ) := by
          apply (div_le_div_iff_of_pos_left zero_lt_one (by positivity) hn').2
          linarith
        linarith
      simpa [midpointCount, hz, abs_of_nonneg hp₀] using hp

private theorem regular_resample_cdf_same_exterior (n : ℕ) (hn : 0 < n) (F : Measure ℝ)
    [IsProbabilityMeasure F] (t : ℝ) (ht : cdf F t = 0 ∨ cdf F t = 1) :
    cdf (SquaredFeatureScore.ensemble (regularEnsemble n F)) t = cdf F t := by
  rw [regular_cdf_count]
  rcases ht with h | h
  · have hnone (i : Fin n) : ¬ regularLevel i ≤ 0 := not_le_of_gt (regular_level_interior i).1
    simp [h, hnone]
  · have hall (i : Fin n) : regularLevel i ≤ 1 := (regular_level_interior i).2.le
    simp [h, hall, show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne']

theorem figure_six_regular_expected_limit (a : PiecewiseLinearCDF.Knot) (tail : List PiecewiseLinearCDF.Knot)
    (h : PiecewiseLinearCDF.Valid a tail) (G : Measure ℝ) [IsProbabilityMeasure G] (hG : Integrable id G) :
    Tendsto (fun n : ℕ =>
      ∫ y, ZamoNaveau2018CRPS.empiricalIntegral (regularEnsemble n (PiecewiseLinearCDF.law a tail)) y ∂G)
      atTop (𝓝 (∫ y, score (PiecewiseLinearCDF.law a tail) y ∂G)) := by
  let F := PiecewiseLinearCDF.law a tail
  letI : IsProbabilityMeasure F := PiecewiseLinearCDF.law_isProbability h
  have hF : Integrable id F := PiecewiseLinearCDF.law_integrable_id a tail h
  have he (n : ℕ) (y : ℝ) : ZamoNaveau2018CRPS.empiricalIntegral (regularEnsemble n F) y =
      score (SquaredFeatureScore.ensemble (regularEnsemble n F)) y := by
    simp only [ZamoNaveau2018CRPS.empiricalIntegral, score, ensemble_cdf]
  change Tendsto (fun n : ℕ => ∫ y, ZamoNaveau2018CRPS.empiricalIntegral (regularEnsemble n F) y ∂G) _ _
  simp_rw [he]
  let width := (PiecewiseLinearCDF.terminal a tail).1 - a.1
  apply tendsto_iff_norm_sub_tendsto_zero.2
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (2 * width))
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let M := SquaredFeatureScore.ensemble (regularEnsemble n F)
  letI : IsProbabilityMeasure M := ensemble_probability _
  have hab := (PiecewiseLinearCDF.terminal_monotone h).1
  have hOutside (t : ℝ) (ht : t ∉ Icc a.1 (PiecewiseLinearCDF.terminal a tail).1) : cdf M t = cdf F t := by
    apply regular_resample_cdf_same_exterior n hn F t
    rw [show cdf F t = _ from PiecewiseLinearCDF.cdf_eq_interpolated a tail h t]
    rcases le_or_gt a.1 t with ha | ha
    · exact Or.inr (PiecewiseLinearCDF.cdf_above h (le_of_lt (lt_of_not_ge fun hb => ht ⟨ha, hb⟩)))
    · exact Or.inl (PiecewiseLinearCDF.cdf_below h ha)
  have hpt (y : ℝ) : |score M y - score F y| ≤ 2 * (1 / (n : ℝ)) * width :=
    CompactCDFScoreError.score_error_of_uniform_cdf_bound M F (ensemble_integrable_id _) hF _ _ hab
      _ (by positivity) y (regular_resample_uniform_cdf_error n hn F) hOutside
  rw [Real.norm_eq_abs, show (2 * width) / (n : ℝ) = 2 * (1 / (n : ℝ)) * width by ring]
  exact CompactCDFScoreError.expected_score_error_of_uniform_bound M F G
    (ensemble_integrable_id _) hF hG _ hpt

end

end GeoLean.Statistics.ZamoNaveauTiedQuantileProtocol

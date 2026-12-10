import GeoLean.Statistics.SquaredFeatureScore
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Variogram scores on finite vectors

The feature for each ordered pair of components is its powered absolute
difference. Component quantities must be on compatible scales. The order
can be any positive real when the required moments exist.
-/

namespace GeoLean.Statistics.VariogramScore

open MeasureTheory ProbabilityTheory
open ProperScoreComposition
open scoped BigOperators ENNReal

noncomputable section

variable {Site : Type*} [Fintype Site]

def differencePower (order : ℝ) (pair : Site × Site) (x : Site → ℝ) : ℝ :=
  |x pair.1 - x pair.2| ^ order

omit [Fintype Site] in
theorem measurable_differencePower (order : ℝ) (pair : Site × Site) :
    Measurable (differencePower order pair) := by
  have hi : Measurable (fun x : Site → ℝ => x pair.1) := measurable_pi_apply pair.1
  have hj : Measurable (fun x : Site → ℝ => x pair.2) := measurable_pi_apply pair.2
  exact (continuous_abs.measurable.comp (hi.sub hj)).pow_const order

def lawFamily (order : ℝ) : Set (Measure (Site → ℝ)) :=
  {P | IsProbabilityMeasure P ∧ ∀ i : Site,
    MemLp (fun x => x i) (ENNReal.ofReal (2 * order)) P}

omit [Fintype Site] in
theorem pair_memLp (order : ℝ) (horder : 0 < order) {P : Measure (Site → ℝ)}
    (hP : P ∈ lawFamily order) (pair : Site × Site) :
    MemLp (differencePower order pair) 2 P := by
  have h := ((hP.2 pair.1).sub (hP.2 pair.2)).norm_rpow_div (ENNReal.ofReal order)
  rwa [← ENNReal.ofReal_div_of_pos horder, mul_div_cancel_right₀ _ horder.ne',
    ENNReal.ofReal_ofNat, ENNReal.toReal_ofReal horder.le] at h

def variogram (order : ℝ) (P : Measure (Site → ℝ)) (pair : Site × Site) : ℝ :=
  (∫ x, differencePower order pair x ∂P) / 2

def score (order : ℝ) (weight : Site × Site → ℝ) : Score (Site → ℝ) :=
  SquaredFeatureScore.score (differencePower order) weight

theorem score_eq_pair_sum (order : ℝ) (weight : Site × Site → ℝ)
    (P : Measure (Site → ℝ)) (y : Site → ℝ) :
    score order weight P y = ∑ pair, weight pair *
        (differencePower order pair y - 2 * variogram order P pair) ^ 2 := by
  unfold score SquaredFeatureScore.score aggregate SquaredFeatureScore.squared variogram
  refine Finset.sum_congr rfl fun pair _ => ?_
  ring

theorem proper (order : ℝ) (horder : 0 < order) (weight : Site × Site → ℝ)
    (hw : ∀ pair, 0 ≤ weight pair) :
    ProperOn (score order weight) (lawFamily order) := by
  have h := SquaredFeatureScore.score_proper (differencePower order) weight hw
  have hmem : ∀ P ∈ lawFamily (Site := Site) order,
      P ∈ SquaredFeatureScore.admissible (differencePower order) :=
    fun P hP => ⟨hP.1, pair_memLp order horder hP⟩
  exact ⟨fun P hP Q hQ => h.integrable P (hmem P hP) Q (hmem Q hQ),
    fun P hP Q hQ => h.optimal P (hmem P hP) Q (hmem Q hQ)⟩

theorem expected_gap (order : ℝ) (horder : 0 < order) (weight : Site × Site → ℝ)
    (P Q : Measure (Site → ℝ)) (hQ : Q ∈ lawFamily order) :
    (∫ y, score order weight P y ∂Q) - (∫ y, score order weight Q y ∂Q) =
      ∑ pair, weight pair * ((∫ x, differencePower order pair x ∂Q) -
        ∫ x, differencePower order pair x ∂P) ^ 2 :=
  SquaredFeatureScore.expected_score_gap (differencePower order) weight P Q
    ⟨hQ.1, pair_memLp order horder hQ⟩

theorem squared_difference_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (x y : Ω → ℝ) (hx : MemLp x 2 P) (hy : MemLp y 2 P) :
    (∫ ω, |x ω - y ω| ^ (2 : ℝ) ∂P) =
      ((∫ ω, x ω ∂P) - ∫ ω, y ω ∂P) ^ 2 +
        (variance x P - 2 * covariance x y P + variance y P) := by
  simp_rw [Real.rpow_two, sq_abs]
  rw [AffineErrorMoments.mse_eq_variance_add_mean_sq hx hy, variance_sub hx hy]
  ring

theorem ensemble_pair_mean {Member : Type*} [Fintype Member]
    (order : ℝ) (sample : Member → Site → ℝ) (pair : Site × Site) :
    (∫ x, differencePower order pair x ∂SquaredFeatureScore.ensemble sample) =
      (∑ m, differencePower order pair (sample m)) / Fintype.card Member :=
  SquaredFeatureScore.integral_ensemble sample _

omit [Fintype Site] in
theorem differencePower_uniform_shift (order : ℝ) (pair : Site × Site)
    (x : Site → ℝ) (shift : ℝ) :
    differencePower order pair (fun i => x i + shift) = differencePower order pair x := by
  unfold differencePower
  rw [add_sub_add_right_eq_sub]

theorem score_forecast_uniform_shift (order : ℝ) (weight : Site × Site → ℝ)
    (P : Measure (Site → ℝ)) (y : Site → ℝ) (shift : ℝ) :
    score order weight (P.map (fun x i => x i + shift)) y = score order weight P y := by
  have hmap : Measurable (fun (x : Site → ℝ) (i : Site) => x i + shift) :=
    measurable_pi_lambda _ fun i => (measurable_pi_apply i).add measurable_const
  simp only [score, SquaredFeatureScore.score, aggregate, SquaredFeatureScore.squared]
  refine Finset.sum_congr rfl fun pair _ => ?_
  rw [integral_map hmap.aemeasurable (measurable_differencePower order pair).aestronglyMeasurable]
  simp_rw [differencePower_uniform_shift]

omit [Fintype Site] in
theorem dirac_mem_lawFamily [MeasurableSingletonClass (Site → ℝ)] (order : ℝ) (x : Site → ℝ) :
    Measure.dirac x ∈ lawFamily order := by
  refine ⟨inferInstance, fun i => ?_⟩
  have hc : MemLp (fun _ : Site → ℝ => x i) (ENNReal.ofReal (2 * order)) (Measure.dirac x) :=
    memLp_const _
  have heq : (fun z : Site → ℝ => z i) =ᵐ[Measure.dirac x] (fun _ => x i) :=
    ae_eq_dirac (fun z : Site → ℝ => z i)
  exact (memLp_congr_ae heq).2 hc

/-- Translation invariance prevents strict propriety even for point forecasts. -/
theorem not_strictly_proper [Nonempty Site] (order : ℝ) (weight : Site × Site → ℝ) :
    ¬StrictlyProperOn (score order weight) (lawFamily order) := by
  intro h
  let x : Site → ℝ := fun _ => 0
  let z : Site → ℝ := fun _ => 1
  have hmap : Measurable (fun (f : Site → ℝ) (i : Site) => f i + 1) :=
    measurable_pi_lambda _ fun i => (measurable_pi_apply i).add measurable_const
  have heq : (Measure.dirac x).map (fun f i => f i + 1) = Measure.dirac z := by
    rw [Measure.map_dirac hmap]
    congr 1
    funext i
    simp [x, z]
  have hs : score order weight (Measure.dirac z) = score order weight (Measure.dirac x) := by
    funext y
    rw [← heq, score_forecast_uniform_shift]
  have hd := h.identifies (Measure.dirac z) (dirac_mem_lawFamily order z)
    (Measure.dirac x) (dirac_mem_lawFamily order x) (by rw [hs])
  obtain ⟨i⟩ := ‹Nonempty Site›
  have hpoint := injective_dirac hd
  have := congrFun hpoint i
  exact one_ne_zero this

theorem sqrt_weight_representation (order : ℝ) (weight : Site × Site → ℝ)
    (hw : ∀ pair, 0 ≤ weight pair) (P : Measure (Site → ℝ)) (y : Site → ℝ) :
    score order weight P y = SquaredFeatureScore.score
      (fun pair x => Real.sqrt (weight pair) * differencePower order pair x) (fun _ => 1) P y := by
  unfold score SquaredFeatureScore.score aggregate SquaredFeatureScore.squared
  refine Finset.sum_congr rfl fun pair _ => ?_
  dsimp only
  rw [integral_const_mul, one_mul, ← mul_sub, mul_pow, Real.sq_sqrt (hw pair)]

omit [Fintype Site] in
/-- The grouped-pair alternative squares after summing the selected
differences. It is proper for fixed groups and weights. -/
theorem grouped_proper {Group : Type*} [Fintype Group] (order : ℝ) (horder : 0 < order)
    (pairs : Group → Finset (Site × Site)) (weight : Group → ℝ)
    (hw : ∀ g, 0 ≤ weight g) :
    ProperOn (SquaredFeatureScore.score
      (fun g y => ∑ pair ∈ pairs g, differencePower order pair y) weight) (lawFamily order) := by
  have h := SquaredFeatureScore.score_proper
    (fun g y => ∑ pair ∈ pairs g, differencePower order pair y) weight hw
  have hm : ∀ P ∈ lawFamily order,
      P ∈ SquaredFeatureScore.admissible (fun g y => ∑ pair ∈ pairs g, differencePower order pair y) :=
    fun P hP => ⟨hP.1, fun g => memLp_finset_sum _ (fun pair _ => pair_memLp order horder hP pair)⟩
  exact ⟨fun P hP Q hQ => h.integrable P (hm P hP) Q (hm Q hQ),
    fun P hP Q hQ => h.optimal P (hm P hP) Q (hm Q hQ)⟩

end

end GeoLean.Statistics.VariogramScore

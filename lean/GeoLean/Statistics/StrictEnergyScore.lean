import GeoLean.Statistics.GaussianKernelDistance
import GeoLean.Statistics.LaplacePower

/-!
# Strict propriety of the Euclidean energy score

On the Borel probability laws with a finite absolute moment of order
(0<α<2), the energy distance is a positive integral of Gaussian kernel
distances. This gives the identification of the verifying law as well as
finite score expectations.
-/

namespace GeoLean.Statistics.StrictEnergyScore

open MeasureTheory Set EnergyScore GaussianKernelDistance

noncomputable section

variable {Site : Type*} [Fintype Site]

def lawFamily (α : ℝ) : Set (Measure (EuclideanSpace ℝ Site)) :=
  {F | IsProbabilityMeasure F ∧ Integrable (fun x : EuclideanSpace ℝ Site => ‖x‖ ^ α) F}

def distance {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (α : ℝ) (F G : Measure E) : ℝ :=
  2 * pairExpectation (normPower α) F G -
    pairExpectation (normPower α) F F - pairExpectation (normPower α) G G

private theorem norm_sq_rpow {E : Type*} [NormedAddCommGroup E] (α : ℝ) (x : E) :
    (‖x‖ ^ 2) ^ (α / 2) = ‖x‖ ^ α := by
  rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
  congr 1
  ring

private theorem laplace_pair {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (α : ℝ) (hα : α ∈ Ioo 0 2)
    (F G : Measure E) [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hF : Integrable (fun x : E => ‖x‖ ^ α) F)
    (hG : Integrable (fun x : E => ‖x‖ ^ α) G) :
    let f := fun t : ℝ => t ^ (-(α / 2) - 1) * (1 - pairExpectation (kernel t) F G)
    IntegrableOn f (Ioi 0) ∧
      (∫ t in Ioi 0, f t) = LaplacePower.normalizer (α / 2) * pairExpectation (normPower α) F G := by
  let q := α / 2
  have hq : q ∈ Ioo 0 1 := ⟨by dsimp [q]; linarith [hα.1], by dsimp [q]; linarith [hα.2]⟩
  let W := (volume : Measure ℝ).restrict (Ioi 0)
  let g := fun p : ℝ × (E × E) =>
    LaplacePower.integrand q p.1 (‖p.2.1 - p.2.2‖ ^ 2)
  have hg (xy : E × E) :
      (∫ t, g (t, xy) ∂W) = LaplacePower.normalizer q * normPower α xy := by
    change (∫ t in Ioi 0, LaplacePower.integrand q t (‖xy.1 - xy.2‖ ^ 2)) = _
    rw [LaplacePower.integral_eq_power q (sq_nonneg _) hq.1]
    exact congrArg (LaplacePower.normalizer q * ·) (norm_sq_rpow α (xy.1 - xy.2))
  have hn (xy : E × E) :
      (∫ t, ‖g (t, xy)‖ ∂W) = ∫ t, g (t, xy) ∂W := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    exact Real.norm_of_nonneg (LaplacePower.integrand_nonnegative q ht.le (sq_nonneg _))
  have hm : Measurable g := by unfold g LaplacePower.integrand; fun_prop
  have hslice (xy : E × E) :
      Integrable (fun t => g (t, xy)) W := by
    simpa only [g, W, IntegrableOn] using
      (LaplacePower.integrable q hq (x := ‖xy.1 - xy.2‖ ^ 2) (sq_nonneg ‖xy.1 - xy.2‖))
  have hi : Integrable g (W.prod (F.prod G)) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).2
    refine ⟨Filter.Eventually.of_forall hslice, ?_⟩
    simp_rw [hn, hg]
    exact (normPower_integrable α hα.1 hF hG).const_mul _
  have hinner : (fun t => ∫ xy, g (t, xy) ∂F.prod G) =ᵐ[W]
      (fun t => t ^ (-q - 1) * (1 - pairExpectation (kernel t) F G)) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    have hk (xy : E × E) :
        g (t, xy) = t ^ (-q - 1) * (1 - kernel t xy) := by
      simp [g, LaplacePower.integrand, kernel]
    simp_rw [hk, integral_const_mul]
    rw [integral_sub (integrable_const _) (kernel_integrable ht.le F G),
      integral_const, measureReal_univ_eq_one, one_smul, pairExpectation]
  refine ⟨hi.integral_prod_left.congr hinner, ?_⟩
  change (∫ t, t ^ (-q - 1) * (1 - pairExpectation (kernel t) F G) ∂W) = _
  rw [← integral_congr_ae hinner, ← integral_prod g hi, integral_prod_symm g hi]
  simp_rw [hg, integral_const_mul, pairExpectation]
  rfl

theorem distance_laplace {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (α : ℝ) (hα : α ∈ Ioo 0 2)
    (F G : Measure E) [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hF : Integrable (fun x : E => ‖x‖ ^ α) F)
    (hG : Integrable (fun x : E => ‖x‖ ^ α) G) :
    let f := fun t => t ^ (-(α / 2) - 1) * gap t F G
    IntegrableOn f (Ioi 0) ∧
      (∫ t in Ioi 0, f t) = LaplacePower.normalizer (α / 2) * distance α F G := by
  let w := fun t : ℝ => t ^ (-(α / 2) - 1)
  let f := fun (A B : Measure E) t => w t * (1 - pairExpectation (kernel t) A B)
  have hform : (fun t => w t * gap t F G) = fun t => 2 * f F G t - f F F t - f G G t := by
    funext t
    unfold f gap
    ring
  have ⟨hFGi, hFG⟩ := laplace_pair α hα F G hF hG
  have ⟨hFFi, hFF⟩ := laplace_pair α hα F F hF hF
  have ⟨hGGi, hGG⟩ := laplace_pair α hα G G hG hG
  have hscale : IntegrableOn (fun t => 2 * f F G t) (Ioi 0) := hFGi.const_mul 2
  have hsub : IntegrableOn (fun t => 2 * f F G t - f F F t) (Ioi 0) := hscale.sub hFFi
  simp only [w] at hform
  dsimp only
  constructor
  · rw [hform]
    exact hsub.sub hGGi
  · rw [hform, integral_sub hsub hGGi, integral_sub hscale hFFi,
      integral_const_mul, hFG, hFF, hGG, distance]
    ring

theorem distance_positive (α : ℝ) (hα : α ∈ Ioo 0 2)
    {F G : Measure (EuclideanSpace ℝ Site)} [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hF : Integrable (fun x : EuclideanSpace ℝ Site => ‖x‖ ^ α) F)
    (hG : Integrable (fun x : EuclideanSpace ℝ Site => ‖x‖ ^ α) G) (hne : F ≠ G) :
    0 < distance α F G := by
  have ⟨hint, hrepr⟩ := distance_laplace α hα F G hF hG
  have hq : α / 2 ∈ Ioo 0 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have hp : ∀ t ∈ Ioi (0 : ℝ), 0 < t ^ (-(α / 2) - 1) * gap t F G := by
    intro t ht
    have ht' : 0 < Real.toNNReal t := Real.toNNReal_pos.mpr ht
    have hg := gap_positive (t := Real.toNNReal t) ht' hne
    rw [Real.coe_toNNReal t ht.le] at hg
    exact mul_pos (Real.rpow_pos_of_pos ht _) hg
  have ha : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 0),
      0 ≤ t ^ (-(α / 2) - 1) * gap t F G := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (hp t ht).le
  have hs : Ioi (0 : ℝ) ⊆ Function.support (fun t => t ^ (-(α / 2) - 1) * gap t F G) :=
    fun t ht => (hp t ht).ne'
  have hz := (integral_pos_iff_support_of_nonneg_ae ha hint).2
    (lt_of_lt_of_le (show 0 < (volume.restrict (Ioi (0 : ℝ))) (Ioi 0) by
      rw [Measure.restrict_apply measurableSet_Ioi, inter_self]
      exact isOpen_Ioi.measure_pos volume nonempty_Ioi) (measure_mono hs))
  rw [hrepr] at hz
  exact pos_of_mul_pos_right hz (LaplacePower.normalizer_positive _ hq).le

theorem strictly_proper (α : ℝ) (hα : α ∈ Ioo 0 2) :
    ProperScoreComposition.StrictlyProperOn (score (normPower α)) (lawFamily (Site := Site) α) := by
  have hstrict (F G : Measure (EuclideanSpace ℝ Site)) (hF : F ∈ lawFamily α)
      (hG : G ∈ lawFamily α) (hne : F ≠ G) :
      (∫ y, score (normPower α) G y ∂G) < ∫ y, score (normPower α) F y ∂G := by
    letI := hF.1
    letI := hG.1
    have hp := distance_positive α hα hF.2 hG.2 hne
    have he := twice_expected_gap (normPower α) F G (normPower_integrable α hα.1 hF.2 hG.2)
      (normPower_integrable α hα.1 hG.2 hG.2)
    change _ = distance α F G at he
    linarith
  exact {
    integrable F hF G hG := by
      letI := hF.1
      letI := hG.1
      exact (normPower_integrable α hα.1 hF.2 hG.2).integral_prod_right.sub (integrable_const _)
    optimal F hF G hG := by
      by_cases h : F = G
      · rw [h]
      · exact (hstrict F G hF hG h).le
    identifies F hF G hG he := by
      by_contra hne
      exact (hstrict F G hF hG hne).ne he.symm
  }

end

end GeoLean.Statistics.StrictEnergyScore

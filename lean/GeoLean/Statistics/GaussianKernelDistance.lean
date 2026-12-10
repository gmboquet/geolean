import GeoLean.Statistics.EnergyScore
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian kernel distance on Euclidean probability laws

The Gaussian covariance (2t I) on frequency space represents
(exp(-t \,\|x-y\|^2)). For positive (t), integration against this law
separates two probability laws by their characteristic functions.
-/

namespace GeoLean.Statistics.GaussianKernelDistance

open MeasureTheory ProbabilityTheory Complex
open scoped BigOperators NNReal InnerProductSpace ComplexConjugate

noncomputable section

variable {Site : Type*} [Fintype Site]

def frequencyLaw (Site : Type*) [Fintype Site] (t : ℝ≥0) :
    Measure (EuclideanSpace ℝ Site) :=
  (Measure.pi (fun _ : Site => gaussianReal 0 (2 * t))).map (WithLp.toLp 2)

instance frequencyLaw_probability (t : ℝ≥0) : IsProbabilityMeasure (frequencyLaw Site t) :=
  Measure.isProbabilityMeasure_map (PiLp.continuous_toLp _ _).measurable.aemeasurable

theorem frequencyLaw_open_positive {t : ℝ≥0} (ht : 0 < t) :
    (frequencyLaw Site t).IsOpenPosMeasure := by
  letI (i : Site) : (gaussianReal 0 (2 * t)).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 (by positivity : 2 * t ≠ 0)).isOpenPosMeasure
  exact (PiLp.continuous_toLp 2 _).isOpenPosMeasure_map
    (WithLp.equiv 2 (Site → ℝ)).symm.surjective

theorem frequencyLaw_charFun (t : ℝ≥0) (x : EuclideanSpace ℝ Site) :
    charFun (frequencyLaw Site t) x = Complex.exp ((-(t : ℝ) * ‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [frequencyLaw, charFun_pi, PiLp.norm_sq_eq_of_L2]
  simp only [charFun_gaussianReal, ofReal_zero, mul_zero, NNReal.coe_mul, NNReal.coe_ofNat,
    ofReal_mul, ofReal_ofNat, ← Complex.exp_sum, ofReal_neg, ofReal_sum, Real.norm_eq_abs, sq_abs,
    ofReal_pow]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem charFun_continuous (F : Measure (EuclideanSpace ℝ Site)) [IsProbabilityMeasure F] :
    Continuous (charFun F) := by
  have h := funext (charFun_eq_fourierIntegral (μ := F))
  rw [h]
  exact (VectorFourier.fourierIntegral_continuous Real.continuous_probChar
    (by exact continuous_inner : Continuous fun p : EuclideanSpace ℝ Site × EuclideanSpace ℝ Site =>
      bilinFormOfRealInner p.1 p.2) (integrable_const (1 : ℂ))).comp continuous_neg

def kernel {E : Type*} [NormedAddCommGroup E] (t : ℝ) (xy : E × E) : ℝ :=
  Real.exp (-t * ‖xy.1 - xy.2‖ ^ 2)

theorem kernel_integrable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {t : ℝ} (ht : 0 ≤ t) (F G : Measure E)
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] :
    Integrable (kernel t) (F.prod G) := by
  refine Integrable.of_bound (by unfold kernel; fun_prop) 1 (Filter.Eventually.of_forall fun xy => ?_)
  rw [kernel, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (sq_nonneg _)

private theorem integral_pair_char (F G : Measure (EuclideanSpace ℝ Site))
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (v : EuclideanSpace ℝ Site) :
    (∫ xy, Real.cos ⟪xy.1 - xy.2, v⟫_ℝ ∂F.prod G) =
      (charFun F v * conj (charFun G v)).re := by
  let ex := fun xy : EuclideanSpace ℝ Site × EuclideanSpace ℝ Site =>
    Complex.exp (⟪xy.1 - xy.2, v⟫_ℝ * I)
  have he : Integrable ex (F.prod G) :=
    Integrable.of_bound (by unfold ex; fun_prop) 1 (Filter.Eventually.of_forall
      fun xy => le_of_eq (norm_exp_ofReal_mul_I ⟪xy.1 - xy.2, v⟫_ℝ))
  calc
    (∫ xy, Real.cos ⟪xy.1 - xy.2, v⟫_ℝ ∂F.prod G) = (∫ xy, ex xy ∂F.prod G).re := by
      have hre : (∫ xy, (ex xy).re ∂F.prod G) = (∫ xy, ex xy ∂F.prod G).re := integral_re he
      simpa only [ex, exp_ofReal_mul_I_re] using hre
    _ = _ := by
      have hsplit (x y : EuclideanSpace ℝ Site) :
          ex (x, y) = Complex.exp (⟪x, v⟫_ℝ * I) * conj (Complex.exp (⟪y, v⟫_ℝ * I)) := by
        change Complex.exp (⟪x - y, v⟫_ℝ * I) = _
        rw [inner_sub_left, ofReal_sub, sub_mul, sub_eq_add_neg, Complex.exp_add, ← Complex.exp_conj]
        simp
      rw [integral_prod _ he]
      simp_rw [hsplit, integral_const_mul, integral_mul_const, integral_conj, ← charFun_apply]

theorem kernel_pair_expectation (t : ℝ≥0) (F G : Measure (EuclideanSpace ℝ Site))
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] :
    EnergyScore.pairExpectation (kernel t) F G =
      ∫ v, (charFun F v * conj (charFun G v)).re ∂frequencyLaw Site t := by
  have hc (u : EuclideanSpace ℝ Site) :
      (∫ v, Real.cos ⟪v, u⟫_ℝ ∂frequencyLaw Site t) = Real.exp (-(t : ℝ) * ‖u‖ ^ 2) := by
    have he : Integrable (fun v => Complex.exp (⟪v, u⟫_ℝ * I)) (frequencyLaw Site t) :=
      Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall
        fun v => le_of_eq (norm_exp_ofReal_mul_I ⟪v, u⟫_ℝ))
    have hre : (∫ v, (Complex.exp (⟪v, u⟫_ℝ * I)).re ∂frequencyLaw Site t) =
        (∫ v, Complex.exp (⟪v, u⟫_ℝ * I) ∂frequencyLaw Site t).re := integral_re he
    simpa only [exp_ofReal_mul_I_re, ← charFun_apply, frequencyLaw_charFun, ofReal_exp, ofReal_re]
      using hre
  let D := fun p : (EuclideanSpace ℝ Site × EuclideanSpace ℝ Site) × EuclideanSpace ℝ Site =>
    Real.cos ⟪p.1.1 - p.1.2, p.2⟫_ℝ
  have hD : Integrable D ((F.prod G).prod (frequencyLaw Site t)) :=
    Integrable.of_bound (by unfold D; fun_prop) 1
      (Filter.Eventually.of_forall fun p => by
        exact Real.abs_cos_le_one ⟪p.1.1 - p.1.2, p.2⟫_ℝ)
  calc
    EnergyScore.pairExpectation (kernel t) F G =
        ∫ xy, ∫ v, D (xy, v) ∂frequencyLaw Site t ∂F.prod G := by
      apply integral_congr_ae
      filter_upwards with xy
      simpa only [D, kernel, real_inner_comm (xy.1 - xy.2)] using (hc (xy.1 - xy.2)).symm
    _ = _ := by
      rw [← integral_prod D hD, integral_prod_symm D hD]
      simp_rw [D, integral_pair_char]

def gap {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (t : ℝ) (F G : Measure E) : ℝ :=
  EnergyScore.pairExpectation (kernel t) F F + EnergyScore.pairExpectation (kernel t) G G -
    2 * EnergyScore.pairExpectation (kernel t) F G

theorem gap_eq_integral (t : ℝ≥0) (F G : Measure (EuclideanSpace ℝ Site))
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] :
    gap (t : ℝ) F G = ∫ v, ‖charFun F v - charFun G v‖ ^ 2 ∂frequencyLaw Site t := by
  have hi (A B : Measure (EuclideanSpace ℝ Site)) [IsProbabilityMeasure A]
      [IsProbabilityMeasure B] :
      Integrable (fun v => (charFun A v * conj (charFun B v)).re) (frequencyLaw Site t) := by
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun v => ?_)
    · exact (Complex.continuous_re.comp ((charFun_continuous A).mul
        (continuous_conj.comp (charFun_continuous B)))).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      refine (abs_re_le_norm _).trans ?_
      rw [Complex.norm_mul, Complex.norm_conj]
      exact mul_le_one₀ (norm_charFun_le_one v) (norm_nonneg _) (norm_charFun_le_one v)
  unfold gap
  simp_rw [kernel_pair_expectation t]
  have hs : Integrable (fun v => (charFun F v * conj (charFun F v)).re +
      (charFun G v * conj (charFun G v)).re) (frequencyLaw Site t) := (hi F F).add (hi G G)
  rw [← integral_const_mul, ← integral_add (hi F F) (hi G G),
    ← integral_sub hs ((hi F G).const_mul 2)]
  apply integral_congr_ae
  filter_upwards with v
  simp only [Complex.sq_norm, Complex.normSq_sub, Complex.mul_conj, Complex.ofReal_re]

theorem gap_nonnegative (t : ℝ≥0) (F G : Measure (EuclideanSpace ℝ Site))
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] : 0 ≤ gap (t : ℝ) F G := by
  rw [gap_eq_integral]
  exact integral_nonneg fun _ => sq_nonneg _

theorem gap_positive {t : ℝ≥0} (ht : 0 < t) {F G : Measure (EuclideanSpace ℝ Site)}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (hFG : F ≠ G) :
    0 < gap (t : ℝ) F G := by
  letI := frequencyLaw_open_positive (Site := Site) ht
  have hc : Continuous (fun v => ‖charFun F v - charFun G v‖ ^ 2) :=
    ((charFun_continuous F).sub (charFun_continuous G)).norm.pow 2
  have hi : Integrable (fun v => ‖charFun F v - charFun G v‖ ^ 2) (frequencyLaw Site t) := by
    apply Integrable.of_bound hc.aestronglyMeasurable 4
    filter_upwards with v
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hb := norm_sub_le (charFun F v) (charFun G v)
    nlinarith [norm_charFun_le_one (μ := F) v, norm_charFun_le_one (μ := G) v,
      norm_nonneg (charFun F v - charFun G v)]
  obtain ⟨v, hv⟩ := Function.ne_iff.mp (fun h => hFG (Measure.ext_of_charFun h))
  rw [gap_eq_integral, integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) hi]
  apply hc.isOpen_support.measure_pos (frequencyLaw Site t)
  exact ⟨v, by simp [Function.mem_support, sub_ne_zero.mpr hv]⟩

end

end GeoLean.Statistics.GaussianKernelDistance

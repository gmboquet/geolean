import Mathlib.Analysis.Matrix.Order
import Mathlib.Probability.Distributions.Gaussian.Basic

/-!
# Finite Gaussian fields with prescribed positive definite covariance

Start from the product of standard real Gaussian laws and apply a
continuous linear matrix map. The covariance is the row Gram matrix.
-/

namespace GeoLean.Statistics.GaussianMatrixLaw

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped BigOperators

noncomputable section

variable {Site : Type*} [Fintype Site]

def standard (Site : Type*) [Fintype Site] : Measure (Site → ℝ) :=
  Measure.pi (fun _ : Site => gaussianReal 0 1)

instance standard_probability : IsProbabilityMeasure (standard Site) := by
  unfold standard
  infer_instance

theorem standard_coordinate (i : Site) : (standard Site).map (fun x => x i) = gaussianReal 0 1 :=
  (measurePreserving_eval (fun _ : Site => gaussianReal 0 1) i).map_eq

private theorem coordinate_memLp (i : Site) : MemLp (fun x => x i) 2 (standard Site) := by
  have hm : Measurable (fun x : Site → ℝ => x i) := measurable_pi_apply i
  apply (memLp_map_measure_iff (g := id) (f := fun x : Site → ℝ => x i)
    (by fun_prop) hm.aemeasurable).mp
  rw [standard_coordinate]
  exact memLp_id_gaussianReal 2

private theorem coordinate_mean (i : Site) : (∫ x, x i ∂standard Site) = 0 := by
  have hm : AEMeasurable (fun x : Site → ℝ => x i) (standard Site) :=
    (measurable_pi_apply i).aemeasurable
  calc
    (∫ x, x i ∂standard Site) = ∫ z, z ∂(standard Site).map (fun x => x i) :=
      (integral_map (f := fun z : ℝ => z) hm aestronglyMeasurable_id).symm
    _ = 0 := by rw [standard_coordinate, integral_id_gaussianReal]

theorem standard_covariance [DecidableEq Site] (i j : Site) :
    covariance (fun x => x i) (fun x => x j) (standard Site) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    rw [if_pos rfl, covariance_self (coordinate_memLp i).aemeasurable,
      ← variance_id_map (coordinate_memLp i).aemeasurable, standard_coordinate]
    exact variance_id_gaussianReal
  · rw [if_neg h]
    have hi : iIndepFun (fun i (x : Site → ℝ) => x i) (standard Site) :=
      iIndepFun_pi (X := fun _ : Site => id) (fun _ => measurable_id.aemeasurable)
    exact (hi.indepFun h).covariance_eq_zero (coordinate_memLp i) (coordinate_memLp j)

private theorem weighted_memLp (a : Site → ℝ) :
    MemLp (fun x : Site → ℝ => ∑ i, a i * x i) 2 (standard Site) :=
  memLp_finset_sum _ fun i _ => (coordinate_memLp i).const_mul _

theorem weighted_mean (a : Site → ℝ) : (∫ x, ∑ i, a i * x i ∂standard Site) = 0 := by
  rw [integral_finset_sum _ (fun i _ => ((coordinate_memLp i).const_mul (a i)).integrable (by norm_num))]
  simp [integral_const_mul, coordinate_mean]

theorem weighted_covariance (a b : Site → ℝ) :
    covariance (fun x => ∑ i, a i * x i) (fun x => ∑ j, b j * x j) (standard Site) =
      ∑ i, a i * b i := by
  classical
  rw [covariance_fun_sum_left (fun i => (coordinate_memLp i).const_mul (a i)) (weighted_memLp b)]
  apply Finset.sum_congr rfl
  intro i _
  rw [covariance_fun_sum_right (fun j => (coordinate_memLp j).const_mul (b j))
    ((coordinate_memLp i).const_mul (a i))]
  simp_rw [covariance_mul_left, covariance_mul_right, standard_covariance, mul_ite, mul_one, mul_zero]
  simp

theorem standard_gaussian : IsGaussian (standard Site) := by
  classical
  apply isGaussian_of_charFunDual_eq
  intro L
  let a := fun i : Site => L (Pi.single i 1)
  have hlinear (i : Site) (z : ℝ) : L.comp (ContinuousLinearMap.single ℝ (fun _ : Site => ℝ) i) z =
      a i * z := by
    change L (Pi.single i z) = _
    have hz : Pi.single i z = z • (Pi.single i 1 : Site → ℝ) := by
      ext k
      by_cases h : k = i
      · subst k; simp
      · simp [Pi.single_eq_of_ne h]
    rw [hz, map_smul, smul_eq_mul, mul_comm]
  have hform : (L : (Site → ℝ) → ℝ) = fun x => ∑ i, a i * x i :=
    funext fun x => by
      rw [← ContinuousLinearMap.sum_comp_single ℝ (fun _ : Site => ℝ) L x]
      simp_rw [hlinear]
  have hv : variance L (standard Site) = ∑ i, a i ^ 2 := by
    rw [hform, ← covariance_self (weighted_memLp a).aemeasurable, weighted_covariance]
    simp [pow_two]
  have hM (i : Site) :
      charFunDual (gaussianReal 0 1) (L.comp (ContinuousLinearMap.single ℝ (fun _ : Site => ℝ) i)) =
        Complex.exp (-((a i ^ 2 : ℝ) : ℂ) / 2) := by
    have hcomp : (L.comp (ContinuousLinearMap.single ℝ (fun _ : Site => ℝ) i) : ℝ → ℝ) =
        fun z => a i * z := funext (hlinear i)
    rw [IsGaussian.charFunDual_eq, hcomp, integral_complex_ofReal, integral_const_mul,
      integral_id_gaussianReal, variance_mul, variance_fun_id_gaussianReal]
    simp [neg_div]
  have hpi : charFunDual (standard Site) L =
      ∏ i, charFunDual (gaussianReal 0 1) (L.comp (ContinuousLinearMap.single ℝ (fun _ : Site => ℝ) i)) :=
    charFunDual_pi L
  rw [hpi]
  simp_rw [hM, ← Complex.exp_sum]
  change _ = Complex.exp ((∫ x, (L x : ℂ) ∂standard Site) * I - (variance L (standard Site) : ℂ) / 2)
  rw [integral_complex_ofReal, hv, hform, weighted_mean]
  simp only [ofReal_zero, zero_mul, zero_sub, ofReal_sum, Finset.sum_div, Finset.sum_neg_distrib,
    neg_div, ofReal_pow]

def matrixMap (B : Matrix Site Site ℝ) : (Site → ℝ) →L[ℝ] (Site → ℝ) :=
  ContinuousLinearMap.pi fun i => ∑ j, B i j • ContinuousLinearMap.proj j

theorem matrixMap_apply (B : Matrix Site Site ℝ) (x : Site → ℝ) (i : Site) :
    matrixMap B x i = ∑ j, B i j * x j := by
  simp [matrixMap, smul_eq_mul]

def realizes (mean : Site → ℝ) (C : Matrix Site Site ℝ) : Prop :=
    ∃ P : Measure (Site → ℝ), IsGaussian P ∧
      (∀ i, (∫ x, x i ∂P) = mean i) ∧
      (∀ i j, covariance (fun x => x i) (fun x => x j) P = C i j)

theorem exists_centered_with_covariance [DecidableEq Site] (C : Matrix Site Site ℝ) (hC : C.PosDef) :
    realizes 0 C := by
  obtain ⟨B, _, hB⟩ := posDef_iff_eq_conjTranspose_mul_self.mp hC
  let L := matrixMap Bᵀ
  letI : IsGaussian (standard Site) := standard_gaussian
  refine ⟨(standard Site).map L, inferInstance, ?_, ?_⟩
  · intro i
    rw [integral_map L.continuous.measurable.aemeasurable
      (measurable_pi_apply i : Measurable (fun x : Site → ℝ => x i)).aestronglyMeasurable]
    simpa only [L, matrixMap_apply] using weighted_mean (Bᵀ i)
  · intro i j
    rw [covariance_map_fun (measurable_pi_apply i).aestronglyMeasurable
      (measurable_pi_apply j).aestronglyMeasurable L.continuous.measurable.aemeasurable]
    simp only [L, matrixMap_apply, weighted_covariance]
    rw [hB, mul_apply, conjTranspose_eq_transpose_of_trivial]
    rfl

theorem exists_with_mean_covariance [DecidableEq Site] (m : Site → ℝ) (C : Matrix Site Site ℝ)
    (hC : C.PosDef) : realizes m C := by
  obtain ⟨P, hGaussian, hmean, hcov⟩ := exists_centered_with_covariance C hC
  letI := hGaussian
  let shift := fun x : Site → ℝ => x + m
  have hs : AEMeasurable shift P := by unfold shift; fun_prop
  have hi (i : Site) : Integrable (fun x => x i) P :=
    IsGaussian.integrable_dual P (ContinuousLinearMap.proj i : (Site → ℝ) →L[ℝ] ℝ)
  refine ⟨P.map shift, inferInstanceAs (IsGaussian (P.map (fun x => x + m))), ?_, ?_⟩
  · intro i
    rw [integral_map hs (measurable_pi_apply i).aestronglyMeasurable]
    simp only [shift, Pi.add_apply]
    rw [integral_add (hi i) (integrable_const _), hmean, Pi.zero_apply, zero_add,
      integral_const, measureReal_univ_eq_one, one_smul]
  · intro i j
    rw [covariance_map_fun (measurable_pi_apply i).aestronglyMeasurable
      (measurable_pi_apply j).aestronglyMeasurable hs]
    simp only [shift, Pi.add_apply]
    rw [covariance_add_const_left (hi i), covariance_add_const_right (hi j), hcov]

end

end GeoLean.Statistics.GaussianMatrixLaw

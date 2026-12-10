import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Moments.Covariance

/-!
# Dawid–Sebastiani score on nonsingular covariance models

The expected quadratic loss splits into a mean error and a trace term.
Positive definite forecast and truth covariances give a nonnegative gap
whose zeros are exactly the matching means and covariances.
-/

namespace GeoLean.Statistics.DawidSebastianiScore

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators MatrixOrder

noncomputable section

variable {Site Ω : Type*} [Fintype Site] [MeasurableSpace Ω]

def mean (P : Measure Ω) (Y : Ω → Site → ℝ) (i : Site) : ℝ :=
  ∫ ω, Y ω i ∂P

def covarianceMatrix (P : Measure Ω) (Y : Ω → Site → ℝ) : Matrix Site Site ℝ :=
  Matrix.of fun i j => covariance (fun ω => Y ω i) (fun ω => Y ω j) P

def quadratic (A : Matrix Site Site ℝ) (x : Site → ℝ) : ℝ :=
  dotProduct x (A *ᵥ x)

private theorem quadratic_expansion (A : Matrix Site Site ℝ) (x : Site → ℝ) :
    quadratic A x = ∑ i, ∑ j, A i j * (x i * x j) := by
  simp only [quadratic, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem quadratic_neg (A : Matrix Site Site ℝ) (x : Site → ℝ) :
    quadratic A (-x) = quadratic A x := by
  simp [quadratic, mulVec_neg]

private theorem mean_shift_product {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (a b : ℝ) :
    (∫ ω, (X ω - a) * (Y ω - b) ∂P) =
      covariance X Y P + ((∫ ω, X ω ∂P) - a) * ((∫ ω, Y ω ∂P) - b) := by
  have hXi := hX.integrable (by norm_num)
  have hYi := hY.integrable (by norm_num)
  have h := covariance_eq_sub (hX.sub (memLp_const a)) (hY.sub (memLp_const b))
  change covariance (fun ω => X ω - a) (fun ω => Y ω - b) P =
    (∫ ω, (X ω - a) * (Y ω - b) ∂P) -
      (∫ ω, X ω - a ∂P) * (∫ ω, Y ω - b ∂P) at h
  rw [covariance_sub_const_left hXi, covariance_sub_const_right hYi,
    integral_sub hXi (integrable_const a), integral_sub hYi (integrable_const b)] at h
  simp only [integral_const, measureReal_univ_eq_one, one_smul] at h
  linarith

theorem expected_quadratic {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : Ω → Site → ℝ) (hY : ∀ i, MemLp (fun ω => Y ω i) 2 P)
    (A : Matrix Site Site ℝ) (m : Site → ℝ) :
    (∫ ω, quadratic A (Y ω - m) ∂P) =
      quadratic A (mean P Y - m) + trace (A * covarianceMatrix P Y) := by
  have h (i j : Site) : Integrable (fun ω => A i j * ((Y ω i - m i) * (Y ω j - m j))) P :=
    (((hY i).sub (memLp_const _)).integrable_mul ((hY j).sub (memLp_const _))).const_mul _
  have hsum (i : Site) :
      (∫ ω, ∑ j, A i j * ((Y ω i - m i) * (Y ω j - m j)) ∂P) =
        ∑ j, ∫ ω, A i j * ((Y ω i - m i) * (Y ω j - m j)) ∂P :=
    integral_finset_sum _ fun j _ => h i j
  simp only [quadratic_expansion, Pi.sub_apply, trace, diag, Matrix.mul_apply]
  rw [integral_finset_sum]
  · simp_rw [hsum, integral_const_mul,
      mean_shift_product (hY _) (hY _), mul_add, Finset.sum_add_distrib, covarianceMatrix,
      Matrix.of_apply]
    have hs : ∀ i j, covariance (fun ω => Y ω i) (fun ω => Y ω j) P =
        covariance (fun ω => Y ω j) (fun ω => Y ω i) P := fun i j => covariance_comm _ _
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => congrArg (A i j * ·) (hs i j)
  · exact fun i _ => integrable_finset_sum _ fun j _ => h i j

theorem quadratic_nonnegative_and_eq_zero {A : Matrix Site Site ℝ} (hA : A.PosDef)
    (x : Site → ℝ) : 0 ≤ quadratic A x ∧ (quadratic A x = 0 ↔ x = 0) := by
  by_cases hx : x = 0
  · simp [hx, quadratic]
  · have hp : 0 < quadratic A x := by simpa [quadratic] using hA.2 x hx
    exact ⟨hp.le, iff_of_false hp.ne' hx⟩

variable [DecidableEq Site]

def score (m : Site → ℝ) (S : Matrix Site Site ℝ) (y : Site → ℝ) : ℝ :=
  Real.log S.det + quadratic S⁻¹ (y - m)

theorem expected_score {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : Ω → Site → ℝ) (hY : ∀ i, MemLp (fun ω => Y ω i) 2 P)
    (m : Site → ℝ) (S : Matrix Site Site ℝ) :
    (∫ ω, score m S (Y ω) ∂P) =
      Real.log S.det + quadratic S⁻¹ (mean P Y - m) + trace (S⁻¹ * covarianceMatrix P Y) := by
  have hi : Integrable (fun ω => quadratic S⁻¹ (Y ω - m)) P := by
    simp only [quadratic_expansion, Pi.sub_apply]
    apply integrable_finset_sum
    intro i _
    apply integrable_finset_sum
    intro j _
    exact (((hY i).sub (memLp_const _)).integrable_mul ((hY j).sub (memLp_const _))).const_mul _
  simp only [score]
  rw [integral_add (integrable_const _) hi, integral_const, measureReal_univ_eq_one, one_smul,
    expected_quadratic Y hY, add_assoc]

theorem trace_logDet_gap {M : Matrix Site Site ℝ} (hM : M.PosDef) :
    0 ≤ trace M - Fintype.card Site - Real.log M.det ∧
      (trace M - Fintype.card Site - Real.log M.det = 0 ↔ M = 1) := by
  let eigen := hM.1.eigenvalues
  have hp (i : Site) : 0 < eigen i := hM.eigenvalues_pos i
  have hg (i : Site) : 0 ≤ eigen i - 1 - Real.log (eigen i) :=
    sub_nonneg.mpr (Real.log_le_sub_one_of_pos (hp i))
  have hexp : trace M - Fintype.card Site - Real.log M.det =
      ∑ i, (eigen i - 1 - Real.log (eigen i)) := by
    rw [hM.1.trace_eq_sum_eigenvalues, hM.1.det_eq_prod_eigenvalues]
    change (∑ i, eigen i) - _ - Real.log (∏ i, eigen i) = _
    rw [Real.log_prod _ _ fun i _ => (hp i).ne']
    simp [Finset.sum_sub_distrib]
  refine ⟨by rw [hexp]; exact Finset.sum_nonneg (fun i _ => hg i), ⟨fun heq => ?_, fun heq => ?_⟩⟩
  · have h1 (i : Site) : eigen i = 1 := by
      have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hg i).1 (hexp ▸ heq) i (by simp)
      by_contra hn
      have hlt := Real.log_lt_sub_one_of_pos (hp i) hn
      linarith
    have hd : diagonal (RCLike.ofReal ∘ hM.1.eigenvalues) = (1 : Matrix Site Site ℝ) := by
      rw [← diagonal_one]
      congr 1
      exact funext fun i => by
        change (RCLike.ofReal (eigen i) : ℝ) = 1
        simp [h1 i]
    rw [hM.1.spectral_theorem, hd, mul_one, ← unitary.coe_star, unitary.coe_mul_star_self]
  · simp [heq, trace_one]

/-- The covariance part is the trace-minus-log-determinant gap of the
truth covariance in forecast-whitened coordinates. -/
theorem covariance_gap {F G : Matrix Site Site ℝ} (hF : F.PosDef) (hG : G.PosDef) :
    0 ≤ Real.log F.det - Real.log G.det + trace (F⁻¹ * G) - Fintype.card Site ∧
      (Real.log F.det - Real.log G.det + trace (F⁻¹ * G) - Fintype.card Site = 0 ↔ F = G) := by
  let B := CFC.sqrt F⁻¹
  have hB : B.PosDef := hF.inv.posDef_sqrt
  have hBB : B * B = F⁻¹ := CFC.sqrt_mul_sqrt_self F⁻¹ hF.inv.posSemidef.nonneg
  have hW : (B * G * B).PosDef := by
    simpa only [hB.1.eq] using hG.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hB.isUnit)
  have htrace : trace (B * G * B) = trace (F⁻¹ * G) := by
    rw [trace_mul_cycle, hBB]
  have hdet : (B * G * B).det * F.det = G.det := by
    have h := F.det_nonsing_inv_mul_det ((isUnit_iff_isUnit_det F).1 hF.isUnit)
    rw [← hBB, det_mul] at h
    rw [det_mul, det_mul]
    calc
      B.det * G.det * B.det * F.det = (B.det * B.det * F.det) * G.det := by ring
      _ = G.det := by rw [h, one_mul]
  have hlog : Real.log (B * G * B).det = Real.log G.det - Real.log F.det := by
    have h := congrArg Real.log hdet
    rw [Real.log_mul hW.det_pos.ne' hF.det_pos.ne'] at h
    linarith
  have hOne : B * F * B = 1 := by
    have h : F * (B * B) = 1 := by
      rw [hBB, F.mul_nonsing_inv ((isUnit_iff_isUnit_det F).1 hF.isUnit)]
    apply hB.isUnit.mul_left_inj.1
    rw [one_mul, Matrix.mul_assoc (B * F) B B, Matrix.mul_assoc B F, h, mul_one]
  have hEq : B * G * B = 1 ↔ F = G := by
    rw [← hOne, hB.isUnit.mul_left_inj, hB.isUnit.mul_right_inj, eq_comm]
  have hForm : Real.log F.det - Real.log G.det + trace (F⁻¹ * G) - Fintype.card Site =
      trace (B * G * B) - Fintype.card Site - Real.log (B * G * B).det := by
    rw [htrace, hlog]
    ring
  rw [hForm, ← hEq]
  exact trace_logDet_gap hW

theorem expected_gap {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : Ω → Site → ℝ) (hY : ∀ i, MemLp (fun ω => Y ω i) 2 P)
    (m : Site → ℝ) (F : Matrix Site Site ℝ) (hF : F.PosDef)
    (hG : (covarianceMatrix P Y).PosDef) :
    0 ≤ (∫ ω, score m F (Y ω) ∂P) -
      (∫ ω, score (mean P Y) (covarianceMatrix P Y) (Y ω) ∂P) ∧
    ((∫ ω, score m F (Y ω) ∂P) =
      (∫ ω, score (mean P Y) (covarianceMatrix P Y) (Y ω) ∂P) ↔
        m = mean P Y ∧ F = covarianceMatrix P Y) := by
  let G := covarianceMatrix P Y
  have hq := quadratic_nonnegative_and_eq_zero hF.inv (mean P Y - m)
  have hc := covariance_gap hF hG
  have h : (∫ ω, score m F (Y ω) ∂P) - (∫ ω, score (mean P Y) G (Y ω) ∂P) =
      quadratic F⁻¹ (mean P Y - m) +
        (Real.log F.det - Real.log G.det + trace (F⁻¹ * G) - Fintype.card Site) := by
    rw [expected_score Y hY, expected_score Y hY]
    change _ + _ + trace (F⁻¹ * G) - (_ + quadratic G⁻¹ (mean P Y - mean P Y) + trace (G⁻¹ * G)) = _
    rw [G.nonsing_inv_mul ((isUnit_iff_isUnit_det G).1 hG.isUnit), trace_one, sub_self]
    simp [quadratic]
    ring
  refine ⟨h.ge.trans' (add_nonneg hq.1 hc.1), ?_⟩
  rw [← sub_eq_zero, h, add_eq_zero_iff_of_nonneg hq.1 hc.1, hq.2, hc.2, sub_eq_zero, eq_comm]

end

end GeoLean.Statistics.DawidSebastianiScore

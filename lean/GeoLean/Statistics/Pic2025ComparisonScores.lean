import GeoLean.Statistics.AffineErrorMoments
import GeoLean.Statistics.DawidSebastianiScore
import GeoLean.Statistics.EnergyScore
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Comparison score expectations in Pic et al. (2025)

Equation (9), Eq. (12), and Appendix B1.6 and B2.2–B2.3.
The multivariate DSS trace uses the source's truth-times-forecast-precision order.
-/

namespace GeoLean.Statistics.Pic2025ComparisonScores

open Matrix MeasureTheory ProbabilityTheory

noncomputable section

variable {Site Ω : Type*} [Fintype Site] [MeasurableSpace Ω]

theorem appendix_b1_6 {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (hY : MemLp Y 2 P) (m σ : ℝ) (_hσ : 0 < σ) :
    (∫ ω, (m - Y ω)^2 / σ^2 + 2 * Real.log σ ∂P) =
      (m - ∫ ω, Y ω ∂P)^2 / σ^2 + variance Y P / σ^2 + 2 * Real.log σ := by
  have hsub : MemLp (fun ω => Y ω - m) 2 P := hY.sub (memLp_const _)
  simp_rw [show ∀ a : ℝ, (m - a)^2 = (a - m)^2 by intro a; ring]
  rw [integral_add (hsub.integrable_sq.div_const _) (integrable_const _),
    integral_const, measureReal_univ_eq_one, one_smul, integral_div]
  have h := AffineErrorMoments.mse_eq_variance_add_mean_sq hY
    (memLp_const m : MemLp (fun _ : Ω => m) 2 P)
  change _ = variance (fun ω => Y ω - m) P +
    ((∫ ω, Y ω ∂P) - ∫ _ : Ω, m ∂P)^2 at h
  simp only [variance_sub_const hY.aestronglyMeasurable, integral_const, measureReal_univ_eq_one,
    one_smul] at h
  rw [h, add_div, add_comm (variance Y P / σ^2)]

theorem appendix_b2_2 [DecidableEq Site] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : Ω → Site → ℝ) (hY : ∀ i, MemLp (fun ω => Y ω i) 2 P)
    (m : Site → ℝ) (F : Matrix Site Site ℝ) (_hF : F.PosDef) :
    (∫ ω, DawidSebastianiScore.score m F (Y ω) ∂P) =
      Real.log F.det + DawidSebastianiScore.quadratic F⁻¹ (m - DawidSebastianiScore.mean P Y) +
        trace (DawidSebastianiScore.covarianceMatrix P Y * F⁻¹) := by
  rw [DawidSebastianiScore.expected_score Y hY, trace_mul_comm,
    ← neg_sub, DawidSebastianiScore.quadratic_neg]

theorem appendix_b2_3 (α : ℝ) (hα : 0 < α) (F G : Measure (EuclideanSpace ℝ Site))
    [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hF : Integrable (fun x : EuclideanSpace ℝ Site => ‖x‖ ^ α) F)
    (hG : Integrable (fun x : EuclideanSpace ℝ Site => ‖x‖ ^ α) G) :
    (∫ y, EnergyScore.score (EnergyScore.normPower α) F y ∂G) =
      (∫ xy, ‖xy.1 - xy.2‖ ^ α ∂F.prod G) - (∫ xy, ‖xy.1 - xy.2‖ ^ α ∂F.prod F) / 2 :=
  EnergyScore.expected_score _ F G (EnergyScore.normPower_integrable α hα hF hG)

theorem equation_12_at_two (F : Measure (EuclideanSpace ℝ Site)) [IsProbabilityMeasure F]
    (hF : MemLp (fun x : EuclideanSpace ℝ Site => x) 2 F) (y : EuclideanSpace ℝ Site) :
    EnergyScore.score (EnergyScore.normPower 2) F y = ‖(∫ x, x ∂F) - y‖ ^ 2 :=
  EnergyScore.squared_norm_score F hF y

end

end GeoLean.Statistics.Pic2025ComparisonScores

import GeoLean.Statistics.DawidSebastianiScore
import GeoLean.Statistics.EnergyScore
import GeoLean.Statistics.EnsembleCovarianceRank
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Comparator scores in Scheuerer and Hamill (2015)

The two negative-oriented population scores are printed on p. 1322.
The rank guard applies when using an ordinary centered sample covariance.
The finite-ensemble energy expectation assumes independent draws from the
case-specific forecast law.
-/

namespace GeoLean.Statistics.ScheuererHamillComparisonScores

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

variable {Site Ω Member : Type*} [Fintype Site] [MeasurableSpace Ω]

theorem section_one_dss [DecidableEq Site] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : Ω → Site → ℝ) (hY : ∀ i, MemLp (fun ω => Y ω i) 2 P)
    (m : Site → ℝ) (F : Matrix Site Site ℝ) (hF : F.PosDef)
    (hG : (DawidSebastianiScore.covarianceMatrix P Y).PosDef) :
    let μ := DawidSebastianiScore.mean P Y
    let G := DawidSebastianiScore.covarianceMatrix P Y
    (∫ ω, DawidSebastianiScore.score μ G (Y ω) ∂P) ≤
      (∫ ω, DawidSebastianiScore.score m F (Y ω) ∂P) ∧
    ((∫ ω, DawidSebastianiScore.score m F (Y ω) ∂P) =
      (∫ ω, DawidSebastianiScore.score μ G (Y ω) ∂P) ↔ m = μ ∧ F = G) := by
  obtain ⟨hgap, heq⟩ := DawidSebastianiScore.expected_gap Y hY m F hF hG
  exact ⟨sub_nonneg.mp hgap, heq⟩

theorem nonsingular_sample_requires_more_members [Fintype Member] [Nonempty Member]
    [DecidableEq Site] (scale : ℝ) (x : Member → Site → ℝ)
    (h : (EnsembleCovarianceRank.sampleCovariance scale x).PosDef) :
    Fintype.card Site < Fintype.card Member := by
  by_contra hn
  exact h.det_pos.ne' (EnsembleCovarianceRank.singular_when_members_le_sites scale x (le_of_not_gt hn))

theorem section_three_empirical_energy [Fintype Member] [DecidableEq Member]
    {P : Measure Ω} [IsProbabilityMeasure P] (F : Measure (EuclideanSpace ℝ Site))
    [IsProbabilityMeasure F] (y : EuclideanSpace ℝ Site)
    (draw : Member → Ω → EuclideanSpace ℝ Site)
    (hm : ∀ i, Measurable (draw i)) (hlaw : ∀ i, P.map (draw i) = F)
    (hi : Pairwise fun i j => IndepFun (draw i) (draw j) P)
    (hF : Integrable (fun x : EuclideanSpace ℝ Site => ‖x‖) F) (hn : 1 < Fintype.card Member) :
    let ES := EnergyScore.score (fun xy : EuclideanSpace ℝ Site × EuclideanSpace ℝ Site =>
      ‖xy.1 - xy.2‖)
    (∫ ω, ES (SquaredFeatureScore.ensemble (fun i => draw i ω)) y ∂P) =
      ES F y + (∫ xy, ‖xy.1 - xy.2‖ ∂F.prod F) / (2 * Fintype.card Member) := by
  let D := EnergyScore.normPower (E := EuclideanSpace ℝ Site) 1
  have hD : Measurable D := by
    change Measurable (fun xy : EuclideanSpace ℝ Site × EuclideanSpace ℝ Site => ‖xy.1 - xy.2‖ ^ (1 : ℝ))
    fun_prop
  have h1 : Integrable (fun x : EuclideanSpace ℝ Site => ‖x‖ ^ (1 : ℝ)) F := by simpa using hF
  have hz (x : EuclideanSpace ℝ Site) : D (x, x) = 0 := by simp [D, EnergyScore.normPower]
  have h := (EnergyScore.expected_ensemble_scores D F y draw hm hlaw hi hD
    (EnergyScore.normPower_observation_integrable 1 one_pos h1 y)
    (EnergyScore.normPower_integrable 1 one_pos h1 h1) hn).1
  simp_rw [← EnergyScore.empirical_score_eq hz] at h
  have hnorm : D = fun xy => ‖xy.1 - xy.2‖ := by
    funext xy
    simp [D, EnergyScore.normPower]
  simpa only [hnorm, EnergyScore.pairExpectation] using h

end

end GeoLean.Statistics.ScheuererHamillComparisonScores

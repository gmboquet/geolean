import GeoLean.Statistics.EnergyScore
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Circular continuous ranked probability score

Grimit, Gneiting, Berrocal and Johnson, University of Washington Technical
Report 493 (January 2006), Section 2.2 and the Appendix, define circular CRPS
as an energy score for angular distance.  The circle is represented by
`AddCircle (2 * π)`, so representatives differing by a full turn are equal and
the quotient metric is exactly the wrapped angular metric.  No real-line CDF,
real first-moment hypothesis, or scalar threshold integral is used.

The exact empirical and deterministic formulae and the expected-gap identity
are proved here.  The source's general Fourier propriety argument and its
numerical von Mises approximations are not asserted by this module.
-/

namespace GeoLean.Statistics.CircularCRPS

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

/-- The circle of radian angles, with period `2π`. -/
abbrev Circle := AddCircle (2 * Real.pi)

/-- Wrapped angular distance in radians. -/
def angularDistance (xy : Circle × Circle) : ℝ := dist xy.1 xy.2

@[simp] theorem angularDistance_self (x : Circle) : angularDistance (x, x) = 0 := by
  simp [angularDistance]

theorem angularDistance_comm (x y : Circle) :
    angularDistance (x, y) = angularDistance (y, x) := by
  exact dist_comm x y

theorem angularDistance_nonneg (xy : Circle × Circle) : 0 ≤ angularDistance xy := by
  exact dist_nonneg

/-- The angular metric is bounded by `π`, including at antipodal points. -/
theorem angularDistance_le_pi (xy : Circle × Circle) : angularDistance xy ≤ Real.pi := by
  rw [angularDistance, dist_eq_norm]
  have h := AddCircle.norm_le_half_period (2 * Real.pi)
    (by positivity : (2 * Real.pi) ≠ 0) (x := xy.1 - xy.2)
  simpa [abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] using h

/-- On representatives already at most `π` apart, quotient distance is the
absolute real difference. -/
theorem angularDistance_coe_eq_abs {x y : ℝ} (h : |x - y| ≤ Real.pi) :
    angularDistance ((x : Circle), (y : Circle)) = |x - y| := by
  rw [angularDistance, dist_eq_norm, ← AddCircle.coe_sub]
  exact (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) (by positivity)).2
    (by simpa [abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] using h)

/-- The other branch of the source's piecewise angular metric. -/
theorem angularDistance_coe_eq_wrap {x y : ℝ}
    (hlo : Real.pi ≤ |x - y|) (hhi : |x - y| < 2 * Real.pi) :
    angularDistance ((x : Circle), (y : Circle)) = 2 * Real.pi - |x - y| := by
  by_cases hxy : 0 ≤ x - y
  · have hd : |x - y| = x - y := abs_of_nonneg hxy
    have hz : |x - y - 2 * Real.pi| = 2 * Real.pi - |x - y| := by
      rw [hd, abs_of_nonpos (by linarith)]
      ring
    have hbound : |x - y - 2 * Real.pi| ≤ Real.pi := by
      rw [hz]
      linarith
    have hc : ((x - y - 2 * Real.pi : ℝ) : Circle) = ((x - y : ℝ) : Circle) := by
      conv_rhs => rw [show x - y = (x - y - 2 * Real.pi) + 2 * Real.pi by ring,
        AddCircle.coe_add_period]
    rw [angularDistance, dist_eq_norm, ← AddCircle.coe_sub, ← hc,
      (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) (by positivity)).2 (by
        simpa [abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] using hbound),
      hz]
  · have hxy' : x - y ≤ 0 := le_of_not_ge hxy
    have hd : |x - y| = -(x - y) := abs_of_nonpos hxy'
    have hz : |x - y + 2 * Real.pi| = 2 * Real.pi - |x - y| := by
      rw [hd, abs_of_nonneg (by linarith)]
      ring
    have hbound : |x - y + 2 * Real.pi| ≤ Real.pi := by
      rw [hz]
      linarith
    have hc : ((x - y + 2 * Real.pi : ℝ) : Circle) = ((x - y : ℝ) : Circle) := by
      exact AddCircle.coe_add_period (2 * Real.pi) (x - y)
    rw [angularDistance, dist_eq_norm, ← AddCircle.coe_sub, ← hc,
      (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) (by positivity)).2 (by
        simpa [abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] using hbound),
      hz]

/-- Wrapping a representative by one full turn does not change angular distance. -/
theorem angularDistance_add_period (x y : ℝ) :
    angularDistance (((x + 2 * Real.pi : ℝ) : Circle), (y : Circle)) =
      angularDistance ((x : Circle), (y : Circle)) := by
  rw [AddCircle.coe_add_period]

theorem measurable_angularDistance : Measurable angularDistance := by
  exact continuous_dist.measurable

/-- Boundedness, not a real-line moment assumption, gives pair integrability. -/
theorem integrable_angularDistance (P Q : Measure Circle)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] : Integrable angularDistance (P.prod Q) := by
  apply (integrable_const Real.pi).mono' measurable_angularDistance.aestronglyMeasurable
  filter_upwards with xy
  rw [Real.norm_of_nonneg (angularDistance_nonneg xy)]
  exact angularDistance_le_pi xy

theorem integrable_angularDistance_observation (P : Measure Circle)
    [IsFiniteMeasure P] (θ : Circle) : Integrable (fun x => angularDistance (x, θ)) P := by
  apply (integrable_const Real.pi).mono'
    (measurable_angularDistance.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  filter_upwards with x
  change ‖angularDistance (x, θ)‖ ≤ Real.pi
  rw [Real.norm_of_nonneg (angularDistance_nonneg (x, θ))]
  exact angularDistance_le_pi (x, θ)

/-- Grimit et al. Eq. (7), with independent copies represented by `P.prod P`. -/
def score (P : Measure Circle) (θ : Circle) : ℝ :=
  (∫ x, angularDistance (x, θ) ∂P) - EnergyScore.pairExpectation angularDistance P P / 2

theorem score_eq_energy (P : Measure Circle) (θ : Circle) :
    score P θ = EnergyScore.score angularDistance P θ := by
  rfl

/-- A deterministic circular forecast has score equal to angular distance. -/
theorem score_dirac (x θ : Circle) : score (Measure.dirac x) θ = angularDistance (x, θ) := by
  rw [score, EnergyScore.pairExpectation, Measure.dirac_prod_dirac]
  simp

/-- Grimit et al. Eq. (8), written with all `M²` ordered pairs. -/
def empiricalScore {Member : Type*} [Fintype Member] [DecidableEq Member]
    (x : Member → Circle) (θ : Circle) : ℝ :=
  (∑ m, angularDistance (x m, θ)) / Fintype.card Member -
    (∑ m, ∑ n, angularDistance (x m, x n)) / (2 * (Fintype.card Member : ℝ) ^ 2)

theorem empiricalScore_eq_energy {Member : Type*} [Fintype Member] [DecidableEq Member]
    (x : Member → Circle) (θ : Circle) :
    empiricalScore x θ = EnergyScore.empiricalScore angularDistance x θ := by
  rw [EnergyScore.empiricalScore, EnergyScore.empirical_pair_sum angularDistance_self,
    empiricalScore, EnergyScore.observationSum]

theorem score_empirical {Member : Type*} [Fintype Member] [DecidableEq Member]
    (x : Member → Circle) (θ : Circle) :
    score (SquaredFeatureScore.ensemble x) θ = empiricalScore x θ := by
  rw [score_eq_energy, EnergyScore.empirical_score_eq angularDistance_self,
    empiricalScore_eq_energy]

/-- The algebraic identity underlying propriety.  Nonnegativity of the right
hand side is the separate Fourier argument in Grimit et al. Eqs. (12)–(14). -/
theorem twice_expected_score_gap (P Q : Measure Circle)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    2 * ((∫ θ, score P θ ∂Q) - ∫ θ, score Q θ ∂Q) =
      2 * EnergyScore.pairExpectation angularDistance P Q -
        EnergyScore.pairExpectation angularDistance P P -
        EnergyScore.pairExpectation angularDistance Q Q := by
  exact EnergyScore.twice_expected_gap angularDistance P Q
    (integrable_angularDistance P Q) (integrable_angularDistance Q Q)

theorem score_integrable (P Q : Measure Circle)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : Integrable (score P) Q := by
  exact (integrable_angularDistance P Q).integral_prod_right.sub (integrable_const _)

end

end GeoLean.Statistics.CircularCRPS

import GeoLean.Statistics.WeightedEmpiricalQuantile
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# Bounded Wasserstein algebra for detrital age spectra

Source: Lipp and Vermeesch (2023), Geochronology 5, 263--270,
DOI 10.5194/gchron-5-263-2023, Eqs. (1)--(4) and Table 1.

This module proves conditional algebra of the printed definitions. It does
not prove the general optimal-transport theorem, the change of variables
between inverse-CDF and CDF-area formulas, or the cited derivation of the
location/spread/shape decomposition. Real scalars use one consistent
coordinate unit throughout.
-/

namespace GeoLean.Statistics.DetritalWasserstein

open scoped BigOperators
open MeasureTheory

/-- The inverse-CDF cost integral in Eq. (1), before the outer root. -/
noncomputable def quantileCost (p : ℕ) (Minv Ninv : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, |Minv t - Ninv t| ^ p

/-- The pth Wasserstein distance in Eq. (1). Positive p is assumed by
theorems that simplify the outer inverse-power root. -/
noncomputable def wasserstein (p : ℕ) (Minv Ninv : ℝ → ℝ) : ℝ :=
  (quantileCost p Minv Ninv) ^ ((p : ℝ)⁻¹)

/-- The CDF-area expression in Eq. (2). -/
noncomputable def cdfDistance (M N : ℝ → ℝ) : ℝ :=
  ∫ x, |M x - N x|

theorem quantileCost_nonneg (p : ℕ) (Minv Ninv : ℝ → ℝ) :
    0 ≤ quantileCost p Minv Ninv := by
  unfold quantileCost
  exact intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => by positivity)

theorem quantileCost_comm (p : ℕ) (Minv Ninv : ℝ → ℝ) :
    quantileCost p Minv Ninv = quantileCost p Ninv Minv := by
  unfold quantileCost
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [abs_sub_comm]

theorem quantileCost_self {p : ℕ} (hp : 0 < p) (Minv : ℝ → ℝ) :
    quantileCost p Minv Minv = 0 := by
  simp [quantileCost, hp.ne']

theorem wasserstein_nonneg (p : ℕ) (Minv Ninv : ℝ → ℝ) :
    0 ≤ wasserstein p Minv Ninv := by
  exact Real.rpow_nonneg (quantileCost_nonneg p Minv Ninv) _

theorem wasserstein_comm (p : ℕ) (Minv Ninv : ℝ → ℝ) :
    wasserstein p Minv Ninv = wasserstein p Ninv Minv := by
  unfold wasserstein
  rw [quantileCost_comm]

theorem wasserstein_self {p : ℕ} (hp : 0 < p) (Minv : ℝ → ℝ) :
    wasserstein p Minv Minv = 0 := by
  rw [wasserstein, quantileCost_self hp]
  exact Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hp.ne'))

theorem wasserstein_one (Minv Ninv : ℝ → ℝ) :
    wasserstein 1 Minv Ninv = ∫ t in (0 : ℝ)..1, |Minv t - Ninv t| := by
  simp [wasserstein, quantileCost]

/-- Constant inverse CDFs represent singleton distributions on [0,1]. -/
theorem constant_quantileCost (p : ℕ) (a b : ℝ) :
    quantileCost p (fun _ => a) (fun _ => b) = |a - b| ^ p := by
  simp [quantileCost]

theorem constant_wasserstein {p : ℕ} (hp : 0 < p) (a b : ℝ) :
    wasserstein p (fun _ => a) (fun _ => b) = |a - b| := by
  rw [wasserstein, constant_quantileCost]
  exact Real.pow_rpow_inv_natCast (abs_nonneg _) hp.ne'

/-- Table 1: singleton samples A and B both have age 1 Ma. -/
theorem table1_A_B {p : ℕ} (hp : 0 < p) :
    wasserstein p (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) = 0 := by
  rw [constant_wasserstein hp]
  norm_num

/-- Table 1: singleton samples A and C differ by 1 Ma. -/
theorem table1_A_C {p : ℕ} (hp : 0 < p) :
    wasserstein p (fun _ => (1 : ℝ)) (fun _ => (2 : ℝ)) = 1 := by
  rw [constant_wasserstein hp]
  norm_num

/-- Table 1: singleton samples A and D differ by 10 Ma. -/
theorem table1_A_D {p : ℕ} (hp : 0 < p) :
    wasserstein p (fun _ => (1 : ℝ)) (fun _ => (11 : ℝ)) = 10 := by
  rw [constant_wasserstein hp]
  norm_num

theorem cdfDistance_nonneg (M N : ℝ → ℝ) : 0 ≤ cdfDistance M N := by
  exact integral_nonneg (fun _ => abs_nonneg _)

theorem cdfDistance_comm (M N : ℝ → ℝ) :
    cdfDistance M N = cdfDistance N M := by
  unfold cdfDistance
  apply integral_congr_ae
  filter_upwards
  intro x
  rw [abs_sub_comm]

theorem cdfDistance_self (M : ℝ → ℝ) : cdfDistance M M = 0 := by
  simp [cdfDistance]

/-- Location contribution in the printed Eq. (3) decomposition. -/
def locationTerm (meanμ meanν : ℝ) : ℝ := (meanμ - meanν) ^ 2

/-- Spread contribution in the printed Eq. (3) decomposition. -/
def spreadTerm (sigmaμ sigmaν : ℝ) : ℝ := (sigmaμ - sigmaν) ^ 2

/-- Shape contribution in Eq. (3); rho is quantile Pearson correlation. -/
def shapeTerm (sigmaμ sigmaν rho : ℝ) : ℝ :=
  2 * sigmaμ * sigmaν * (1 - rho)

/-- The printed right-hand side of Eq. (3). This definition is not a
standalone derivation of that equation from optimal transport. -/
def squaredW2Decomposition (meanμ meanν sigmaμ sigmaν rho : ℝ) : ℝ :=
  locationTerm meanμ meanν + spreadTerm sigmaμ sigmaν +
    shapeTerm sigmaμ sigmaν rho

theorem locationTerm_nonneg (meanμ meanν : ℝ) :
    0 ≤ locationTerm meanμ meanν := sq_nonneg _

theorem spreadTerm_nonneg (sigmaμ sigmaν : ℝ) :
    0 ≤ spreadTerm sigmaμ sigmaν := sq_nonneg _

theorem shapeTerm_nonneg {sigmaμ sigmaν rho : ℝ}
    (hμ : 0 ≤ sigmaμ) (hν : 0 ≤ sigmaν) (hrho : rho ≤ 1) :
    0 ≤ shapeTerm sigmaμ sigmaν rho := by
  unfold shapeTerm
  have hproduct : 0 ≤ sigmaμ * sigmaν := mul_nonneg hμ hν
  nlinarith

theorem shapeTerm_pos {sigmaμ sigmaν rho : ℝ}
    (hμ : 0 < sigmaμ) (hν : 0 < sigmaν) (hrho : rho < 1) :
    0 < shapeTerm sigmaμ sigmaν rho := by
  unfold shapeTerm
  have hproduct : 0 < sigmaμ * sigmaν := mul_pos hμ hν
  nlinarith

theorem shapeTerm_of_perfect_correlation (sigmaμ sigmaν : ℝ) :
    shapeTerm sigmaμ sigmaν 1 = 0 := by
  simp [shapeTerm]

theorem squaredW2Decomposition_nonneg {meanμ meanν sigmaμ sigmaν rho : ℝ}
    (hμ : 0 ≤ sigmaμ) (hν : 0 ≤ sigmaν) (hrho : rho ≤ 1) :
    0 ≤ squaredW2Decomposition meanμ meanν sigmaμ sigmaν rho := by
  exact add_nonneg
    (add_nonneg (locationTerm_nonneg _ _) (spreadTerm_nonneg _ _))
    (shapeTerm_nonneg hμ hν hrho)

theorem squaredW2Decomposition_eq_zero_of_equal_moments
    (meanμ meanν sigmaμ sigmaν : ℝ)
    (hmean : meanμ = meanν) (hspread : sigmaμ = sigmaν) :
    squaredW2Decomposition meanμ meanν sigmaμ sigmaν 1 = 0 := by
  simp [squaredW2Decomposition, locationTerm, spreadTerm, shapeTerm,
    hmean, hspread]

/-- If the nonnegative decomposition vanishes, location and spread match
and the shape term vanishes. Vanishing shape need not imply rho=1 when a
standard deviation is zero. -/
theorem eq_moments_and_shape_zero_of_squaredW2Decomposition_eq_zero
    {meanμ meanν sigmaμ sigmaν rho : ℝ}
    (hμ : 0 ≤ sigmaμ) (hν : 0 ≤ sigmaν) (hrho : rho ≤ 1)
    (hzero : squaredW2Decomposition meanμ meanν sigmaμ sigmaν rho = 0) :
    meanμ = meanν ∧ sigmaμ = sigmaν ∧ shapeTerm sigmaμ sigmaν rho = 0 := by
  have hlocation := locationTerm_nonneg meanμ meanν
  have hspread := spreadTerm_nonneg sigmaμ sigmaν
  have hshape := shapeTerm_nonneg hμ hν hrho
  have hlocationZero : locationTerm meanμ meanν = 0 := by
    unfold squaredW2Decomposition at hzero
    linarith
  have hspreadZero : spreadTerm sigmaμ sigmaν = 0 := by
    unfold squaredW2Decomposition at hzero
    linarith
  have hshapeZero : shapeTerm sigmaμ sigmaν rho = 0 := by
    unfold squaredW2Decomposition at hzero
    linarith
  have hlocationSquare : (meanμ - meanν) ^ 2 = 0 := by
    simpa [locationTerm] using hlocationZero
  have hspreadSquare : (sigmaμ - sigmaν) ^ 2 = 0 := by
    simpa [spreadTerm] using hspreadZero
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hlocationSquare),
    sub_eq_zero.mp (sq_eq_zero_iff.mp hspreadSquare), hshapeZero⟩

theorem squaredW2Decomposition_of_perfect_correlation
    (meanμ meanν sigmaμ sigmaν : ℝ) :
    squaredW2Decomposition meanμ meanν sigmaμ sigmaν 1 =
      (meanμ - meanν) ^ 2 + (sigmaμ - sigmaν) ^ 2 := by
  simp [squaredW2Decomposition, locationTerm, spreadTerm, shapeTerm]

/-- A common translation changes neither the location difference nor any
other Eq. (3) contribution. -/
theorem squaredW2Decomposition_translation
    (meanμ meanν sigmaμ sigmaν rho offset : ℝ) :
    squaredW2Decomposition (meanμ + offset) (meanν + offset)
      sigmaμ sigmaν rho =
    squaredW2Decomposition meanμ meanν sigmaμ sigmaν rho := by
  unfold squaredW2Decomposition locationTerm
  ring_nf

variable {Observation : Type*} [Fintype Observation]

/-- Mean of the normalized Dirac mixture in Eq. (4). -/
noncomputable def empiricalMean (weights values : Observation → ℝ) : ℝ :=
  ∑ i, weights i * values i

/-- Second moment of the normalized Dirac mixture in Eq. (4). -/
noncomputable def empiricalSecondMoment (weights values : Observation → ℝ) : ℝ :=
  ∑ i, weights i * values i ^ 2

/-- Population variance of a normalized weighted empirical distribution. -/
noncomputable def empiricalVariance (weights values : Observation → ℝ) : ℝ :=
  empiricalSecondMoment weights values - empiricalMean weights values ^ 2

/-- Standard deviation used to instantiate sigma in Eq. (3). -/
noncomputable def empiricalStandardDeviation (weights values : Observation → ℝ) : ℝ :=
  Real.sqrt (empiricalVariance weights values)

theorem empiricalMean_constant (weights : Observation → ℝ) (c : ℝ)
    (htotal : ∑ i, weights i = 1) :
    empiricalMean weights (fun _ => c) = c := by
  unfold empiricalMean
  rw [← Finset.sum_mul, htotal, one_mul]

/-- Centered-sum form of weighted population variance. -/
theorem empiricalVariance_eq_centered (weights values : Observation → ℝ)
    (htotal : ∑ i, weights i = 1) :
    empiricalVariance weights values =
      ∑ i, weights i * (values i - empiricalMean weights values) ^ 2 := by
  classical
  let meanValue := empiricalMean weights values
  have hexpand :
      (∑ i, weights i * (values i - meanValue) ^ 2) =
        (∑ i, weights i * values i ^ 2) -
          2 * meanValue * (∑ i, weights i * values i) +
            meanValue ^ 2 * (∑ i, weights i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold empiricalVariance empiricalSecondMoment
  change (∑ i, weights i * values i ^ 2) - meanValue ^ 2 =
    ∑ i, weights i * (values i - meanValue) ^ 2
  rw [hexpand, htotal]
  dsimp [meanValue]
  unfold empiricalMean
  ring

theorem empiricalVariance_nonneg {weights : Observation → ℝ} (values : Observation → ℝ)
    (hw : ∀ i, 0 ≤ weights i) (htotal : ∑ i, weights i = 1) :
    0 ≤ empiricalVariance weights values := by
  rw [empiricalVariance_eq_centered weights values htotal]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))

/-- Positive-weight members of a zero-variance empirical distribution all
equal its mean. Zero-weight support is deliberately unconstrained. -/
theorem eq_empiricalMean_of_positive_weight_of_variance_zero
    {weights : Observation → ℝ} (values : Observation → ℝ)
    (hw : ∀ i, 0 ≤ weights i) (htotal : ∑ i, weights i = 1)
    (hzero : empiricalVariance weights values = 0)
    {i : Observation} (hi : 0 < weights i) :
    values i = empiricalMean weights values := by
  rw [empiricalVariance_eq_centered weights values htotal] at hzero
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ Finset.univ) => mul_nonneg (hw j) (sq_nonneg _))).mp hzero
      i (Finset.mem_univ i)
  have hsquare : (values i - empiricalMean weights values) ^ 2 = 0 := by
    rcases mul_eq_zero.mp hterm with hweight | hsquare
    · linarith
    · exact hsquare
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsquare)

theorem empiricalStandardDeviation_nonneg (weights values : Observation → ℝ) :
    0 ≤ empiricalStandardDeviation weights values := Real.sqrt_nonneg _

theorem empiricalStandardDeviation_sq {weights : Observation → ℝ}
    (values : Observation → ℝ) (hw : ∀ i, 0 ≤ weights i)
    (htotal : ∑ i, weights i = 1) :
    empiricalStandardDeviation weights values ^ 2 = empiricalVariance weights values := by
  exact Real.sq_sqrt (empiricalVariance_nonneg values hw htotal)

/-- Uniform observation weights from Eq. (4). -/
noncomputable def uniformWeight (n : ℕ) : Fin n → ℝ := fun _ => (n : ℝ)⁻¹

theorem sum_uniformWeight {n : ℕ} (hn : 0 < n) :
    (∑ i, uniformWeight n i) = 1 := by
  simp [uniformWeight, nsmul_eq_mul, Nat.cast_ne_zero.mpr hn.ne']

theorem empiricalMean_uniform {n : ℕ} (values : Fin n → ℝ) :
    empiricalMean (uniformWeight n) values =
      (∑ i, values i) / (n : ℝ) := by
  unfold empiricalMean uniformWeight
  rw [← Finset.mul_sum]
  simp [div_eq_mul_inv, mul_comm]

theorem empiricalVariance_uniform_nonneg {n : ℕ} (hn : 0 < n)
    (values : Fin n → ℝ) :
    0 ≤ empiricalVariance (uniformWeight n) values := by
  exact empiricalVariance_nonneg values
    (fun i => inv_nonneg.mpr (Nat.cast_nonneg n)) (sum_uniformWeight hn)

/-- The ECDF step function attached to Eq. (4), reusing the shared module. -/
noncomputable def empiricalCDF (weights values : Observation → ℝ) (atMost : ℝ) : ℝ :=
  WeightedEmpiricalQuantile.cumulative weights values atMost

/-- A generalized empirical inverse-CDF value at probability target. -/
def EmpiricalQuantile (weights values : Observation → ℝ) (target value : ℝ) : Prop :=
  WeightedEmpiricalQuantile.IsQuantile weights values target value

theorem empiricalQuantile_unique {weights values : Observation → ℝ}
    {target a b : ℝ} (hw : ∀ i, 0 ≤ weights i)
    (ha : EmpiricalQuantile weights values target a)
    (hb : EmpiricalQuantile weights values target b) : a = b := by
  exact WeightedEmpiricalQuantile.unique hw ha hb

theorem existsUnique_empiricalQuantile (weights values : Observation → ℝ)
    {target : ℝ} (hw : ∀ i, 0 ≤ weights i) (htotal : ∑ i, weights i = 1)
    (htarget : target ∈ Set.Ioc 0 1) :
    ∃! value, EmpiricalQuantile weights values target value := by
  exact WeightedEmpiricalQuantile.existsUnique_quantile weights values hw
    htarget.1 (by simpa [htotal] using htarget.2)

/-- Pointwise observation perturbations bound every corresponding empirical
quantile perturbation. This is the shared finite-support stability result,
not a general continuity theorem for arbitrary distributions. -/
theorem empiricalQuantile_abs_sub_le {weights values reference : Observation → ℝ}
    {target value referenceValue tolerance : ℝ} (hw : ∀ i, 0 ≤ weights i)
    (hv : EmpiricalQuantile weights values target value)
    (hr : EmpiricalQuantile weights reference target referenceValue)
    (h : ∀ i, |values i - reference i| ≤ tolerance) :
    |value - referenceValue| ≤ tolerance := by
  exact WeightedEmpiricalQuantile.quantile_abs_sub_le hw hv hr h

#print axioms quantileCost
#print axioms wasserstein
#print axioms cdfDistance
#print axioms quantileCost_nonneg
#print axioms quantileCost_comm
#print axioms quantileCost_self
#print axioms wasserstein_nonneg
#print axioms wasserstein_comm
#print axioms wasserstein_self
#print axioms wasserstein_one
#print axioms constant_quantileCost
#print axioms constant_wasserstein
#print axioms table1_A_B
#print axioms table1_A_C
#print axioms table1_A_D
#print axioms cdfDistance_nonneg
#print axioms cdfDistance_comm
#print axioms cdfDistance_self
#print axioms locationTerm
#print axioms spreadTerm
#print axioms shapeTerm
#print axioms squaredW2Decomposition
#print axioms locationTerm_nonneg
#print axioms spreadTerm_nonneg
#print axioms shapeTerm_nonneg
#print axioms shapeTerm_pos
#print axioms shapeTerm_of_perfect_correlation
#print axioms squaredW2Decomposition_nonneg
#print axioms squaredW2Decomposition_eq_zero_of_equal_moments
#print axioms eq_moments_and_shape_zero_of_squaredW2Decomposition_eq_zero
#print axioms squaredW2Decomposition_of_perfect_correlation
#print axioms squaredW2Decomposition_translation
#print axioms empiricalMean
#print axioms empiricalSecondMoment
#print axioms empiricalVariance
#print axioms empiricalStandardDeviation
#print axioms empiricalMean_constant
#print axioms empiricalVariance_eq_centered
#print axioms empiricalVariance_nonneg
#print axioms eq_empiricalMean_of_positive_weight_of_variance_zero
#print axioms empiricalStandardDeviation_nonneg
#print axioms empiricalStandardDeviation_sq
#print axioms uniformWeight
#print axioms sum_uniformWeight
#print axioms empiricalMean_uniform
#print axioms empiricalVariance_uniform_nonneg
#print axioms empiricalCDF
#print axioms EmpiricalQuantile
#print axioms empiricalQuantile_unique
#print axioms existsUnique_empiricalQuantile
#print axioms empiricalQuantile_abs_sub_le

end GeoLean.Statistics.DetritalWasserstein

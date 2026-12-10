import GeoLean.Dynamics.AdsorptionIsothermAlgebra
import GeoLean.Dynamics.GuavaCongoRedKinetics

/-!
# Bounded graphene-oxide adsorption and displayed-data diagnostics

Jingjie Yang, Siroos Shojaei, and Saeed Shojaei, *Removal of drug and dye from
aqueous solutions by graphene oxide: Adsorption studies and chemometrics
methods*, npj Clean Water 5 (2022), article 5, DOI
`10.1038/s41545-022-00148-3`; original version-of-record PDF SHA-256
`3e1e8a4d9fd8e175adcd899a367409f9217bba5545e785b0f460049856a148a4`.
The sources are physical page 3, Eqs. (1)--(2) and Table 2; physical page 5,
Table 3; physical pages 7--8, Eqs. (3)--(22); and the abstract on page 1.

Only exact scalar algebra and arithmetic of displayed decimals are certified.
The isotherm, kinetic, and thermodynamic equations are empirical premises, not
mechanistic consequences. Real scalars presuppose coherent units. The RSM
polynomials use exact rationals because their coefficients and the Table 3
coded point are displayed decimals. The residuals below compare the printed
polynomials with the printed predictions; they do not reconstruct an
unreported fitting run or identify which displayed value is erroneous.

Eq. (15) prints `q_e` on the left although its prose uses `q_t`; this module
does not silently repair that notation. Eq. (21) uses the displayed base-ten
conversion factor 2.303. The separate natural-log theorem below is exact and
does not assert `ln 10 = 2.303`. No numerical fit, uncertainty estimate,
mechanism, or complete-paper theorem is claimed.
-/

namespace GeoLean.Dynamics.GrapheneOxideAdsorptionDiagnostics

open GeoLean.Dynamics.AdsorptionIsothermAlgebra
open GeoLean.Dynamics.GuavaCongoRedKinetics

/-- Eq. (3): removal percentage from initial and equilibrium concentrations. -/
noncomputable def removalPercent (C0 Ce : ℝ) : ℝ := (C0 - Ce) / C0 * 100

/-- Eq. (7): Langmuir--Freundlich empirical capacity, with real `rpow`. -/
noncomputable def langmuirFreundlichCapacity (K n Ce qmax : ℝ) : ℝ :=
  (K * Ce) ^ n * qmax / (1 + (K * Ce) ^ n)

/-- Eq. (8): Redlich--Peterson empirical capacity, with real `rpow`. -/
noncomputable def redlichPetersonCapacity (K n Ce qmax : ℝ) : ℝ :=
  K * Ce * qmax / (1 + (K * Ce) ^ n)

/-- Eq. (9): Toth empirical capacity; both displayed exponents are real. -/
noncomputable def tothCapacity (K n Ce qmax : ℝ) : ℝ :=
  K * Ce * qmax / (1 + (K * Ce) ^ n) ^ (1 / n : ℝ)

/-- Eq. (10): Khan empirical capacity, with real `rpow`. -/
noncomputable def khanCapacity (K n Ce qmax : ℝ) : ℝ :=
  K * Ce * qmax / (1 + K * Ce) ^ n

/-- Eq. (17): the printed integrated Elovich sum on its positive log domain. -/
noncomputable def elovichIntegrated (alpha beta t : ℝ) : ℝ :=
  (1 / beta) * Real.log (alpha * beta) + (1 / beta) * Real.log t

/-- Eq. (1): the displayed ENF quadratic response-surface polynomial. -/
def enfRSM (X1 X2 X3 X4 X5 : ℚ) : ℚ :=
  6383 / 100 + 640 / 100 * X1 - 897 / 100 * X2 - 778 / 100 * X3 +
    587 / 100 * X4 + 741 / 100 * X5 - 81 / 100 * X1 * X2 -
    199 / 100 * X1 * X3 - 50 / 100 * X1 * X4 + 154 / 100 * X1 * X5 +
    85 / 100 * X2 * X3 + 175 / 100 * X2 * X4 - 49 / 100 * X2 * X5 +
    240 / 100 * X3 * X4 - 243 / 100 * X3 * X5 - 21 / 10 * X4 * X5 -
    183 / 100 * X1 ^ 2 - 112 / 100 * X2 ^ 2 - 131 / 100 * X3 ^ 2 -
    529 / 100 * X4 ^ 2 - 163 / 100 * X5 ^ 2

/-- Eq. (2): the displayed RhB quadratic response-surface polynomial. -/
def rhbRSM (X1 X2 X3 X4 X5 : ℚ) : ℚ :=
  6600 / 100 + 736 / 100 * X1 - 692 / 100 * X2 - 597 / 100 * X3 +
    426 / 100 * X4 + 513 / 100 * X5 + 5 / 100 * X1 * X2 -
    59 / 100 * X1 * X3 + 19 / 100 * X1 * X4 + 3 / 100 * X1 * X5 +
    34 / 100 * X2 * X3 - 18 / 100 * X2 * X4 - 87 / 100 * X2 * X5 -
    64 / 100 * X3 * X4 - 50 / 100 * X3 * X5 + 68 / 100 * X4 * X5 -
    369 / 100 * X1 ^ 2 - 186 / 100 * X2 ^ 2 - 155 / 100 * X3 ^ 2 -
    379 / 100 * X4 ^ 2 - 147 / 100 * X5 ^ 2

/-- Eq. (3) gives the concentration loss after multiplying by `C0`. -/
theorem removal_mass_balance {C0 Ce : ℝ} (initialNonzero : C0 ≠ 0) :
    C0 * (removalPercent C0 Ce / 100) = C0 - Ce := by
  unfold removalPercent
  field_simp [initialNonzero]

/-- Eq. (4), reusing the shared batch-depletion definition. -/
theorem batch_eq4_mass_balance {C0 Ce V m : ℝ} (massNonzero : m ≠ 0) :
    m * batchDepletion C0 Ce V m = V * (C0 - Ce) := by
  rw [batchDepletion_mass_balance massNonzero]
  ring

/-- Eqs. (3)--(4) couple percent removal to finite batch adsorbed mass. -/
theorem removal_capacity_coupling {C0 Ce V m : ℝ}
    (massNonzero : m ≠ 0) (initialNonzero : C0 ≠ 0) :
    m * batchDepletion C0 Ce V m = V * C0 * (removalPercent C0 Ce / 100) := by
  calc
    m * batchDepletion C0 Ce V m = V * (C0 - Ce) := batch_eq4_mass_balance massNonzero
    _ = V * (C0 * (removalPercent C0 Ce / 100)) := by
      rw [removal_mass_balance initialNonzero]
    _ = V * C0 * (removalPercent C0 Ce / 100) := by ring

/-- At exponent one, Eq. (7) is exactly the shared Langmuir closure Eq. (5). -/
theorem langmuirFreundlich_n_one (K Ce qmax : ℝ) :
    langmuirFreundlichCapacity K 1 Ce qmax = langmuirCapacity qmax K Ce := by
  simp only [langmuirFreundlichCapacity, langmuirCapacity, Real.rpow_one]
  ring

/-- At exponent one, Eq. (8) is exactly the shared Langmuir closure Eq. (5). -/
theorem redlichPeterson_n_one (K Ce qmax : ℝ) :
    redlichPetersonCapacity K 1 Ce qmax = langmuirCapacity qmax K Ce := by
  simp only [redlichPetersonCapacity, langmuirCapacity, Real.rpow_one]
  ring

/-- At exponent one, Eq. (9) is exactly the shared Langmuir closure Eq. (5). -/
theorem toth_n_one (K Ce qmax : ℝ) :
    tothCapacity K 1 Ce qmax = langmuirCapacity qmax K Ce := by
  simp only [tothCapacity, langmuirCapacity, Real.rpow_one]
  norm_num
  ring

/-- The article's stated `n = 1` special case of Khan Eq. (10) is Langmuir. -/
theorem khan_n_one (K Ce qmax : ℝ) :
    khanCapacity K 1 Ce qmax = langmuirCapacity qmax K Ce := by
  simp only [khanCapacity, langmuirCapacity, Real.rpow_one]
  ring

/-- Eq. (14), obtained by reusing the exact zero-initial-uptake solution of
Eq. (13) and protecting every displayed denominator. -/
theorem source_pseudoSecond_eq14 {qe k2 t : ℝ}
    (equilibriumNonzero : qe ≠ 0) (rateNonzero : k2 ≠ 0)
    (timeNonzero : t ≠ 0) (denominatorNonzero : 1 + k2 * qe * t ≠ 0) :
    t / pseudoSecondSolution qe k2 t = 1 / (k2 * qe ^ 2) + t / qe :=
  pseudoSecondSolution_linearized equilibriumNonzero rateNonzero timeNonzero denominatorNonzero

/-- The Eq. (14) slope `a = 1/qe` and intercept `c = 1/(k2*qe²)`
recover the two empirical parameters when both displayed coefficients are
nonzero. This says nothing about the regression that produced them. -/
theorem pseudoSecond_parameter_recovery {qe k2 a c : ℝ}
    (slopeNonzero : a ≠ 0) (interceptNonzero : c ≠ 0)
    (slope : a = 1 / qe) (intercept : c = 1 / (k2 * qe ^ 2)) :
    qe = 1 / a ∧ k2 = a ^ 2 / c := by
  have equilibriumNonzero : qe ≠ 0 := by
    intro equilibriumZero
    apply slopeNonzero
    simp [slope, equilibriumZero]
  have rateNonzero : k2 ≠ 0 := by
    intro rateZero
    apply interceptNonzero
    simp [intercept, rateZero]
  constructor
  · rw [slope]
    field_simp [equilibriumNonzero]
  · rw [slope, intercept]
    field_simp [equilibriumNonzero, rateNonzero]

/-- On `alpha*beta > 0` and `t > 0`, Eq. (17) combines into one logarithm. -/
theorem elovich_log_combined {alpha beta t : ℝ}
    (productPositive : 0 < alpha * beta) (timePositive : 0 < t) :
    elovichIntegrated alpha beta t = (1 / beta) * Real.log (alpha * beta * t) := by
  unfold elovichIntegrated
  rw [Real.log_mul (ne_of_gt productPositive) (ne_of_gt timePositive)]
  ring

/-- For Eq. (17), slope `a = 1/beta` and intercept
`c = (1/beta)*log(alpha*beta)` recover beta and the positive product
`alpha*beta`; the large-time approximation behind the printed fit is not
proved here. -/
theorem elovich_parameter_recovery {alpha beta a c : ℝ}
    (productPositive : 0 < alpha * beta) (slopeNonzero : a ≠ 0)
    (slope : a = 1 / beta) (intercept : c = (1 / beta) * Real.log (alpha * beta)) :
    beta = 1 / a ∧ alpha * beta = Real.exp (c / a) := by
  have betaNonzero : beta ≠ 0 := by
    intro betaZero
    apply slopeNonzero
    simp [slope, betaZero]
  have logRelation : Real.log (alpha * beta) = c / a := by
    rw [slope, intercept]
    field_simp [betaNonzero]
  constructor
  · rw [slope]
    field_simp [betaNonzero]
  · rw [← logRelation, Real.exp_log productPositive]

/-- Eq. (18) is an exact concentration ratio when `Ce` is nonzero. -/
theorem equilibriumRatio_mass_balance {Cs Ce Kc : ℝ}
    (equilibriumNonzero : Ce ≠ 0) (ratio : Kc = Cs / Ce) :
    Ce * Kc = Cs := by
  rw [ratio]
  field_simp [equilibriumNonzero]

/-- Combining Eqs. (19)--(20) gives the exact natural-log van't Hoff form.
The separate printed base-ten Eq. (21) requires its own logarithm-conversion
interpretation; no exact `ln 10 = 2.303` assertion is made. -/
theorem gibbs_vant_hoff_natural_log {R T Kc DeltaG DeltaH DeltaS : ℝ}
    (gasConstantNonzero : R ≠ 0) (temperatureNonzero : T ≠ 0)
    (gibbsEnergy : DeltaG = -R * T * Real.log Kc)
    (gibbsHelmholtz : DeltaG = DeltaH - T * DeltaS) :
    Real.log Kc = DeltaS / R - (DeltaH / R) * (1 / T) := by
  rw [gibbsEnergy] at gibbsHelmholtz
  field_simp [gasConstantNonzero, temperatureNonzero]
  nlinarith [gibbsHelmholtz]

/-- Eq. (21)'s displayed slope and intercept recover `DeltaH` and `DeltaS`
with the source's explicit 2.303 conversion factor and nonzero `R`. -/
theorem eq21_coefficient_recovery {R DeltaH DeltaS a c : ℝ}
    (gasConstantNonzero : R ≠ 0)
    (slope : a = -DeltaH / ((2303 / 1000 : ℝ) * R))
    (intercept : c = DeltaS / ((2303 / 1000 : ℝ) * R)) :
    DeltaH = -(2303 / 1000 : ℝ) * R * a ∧
      DeltaS = (2303 / 1000 : ℝ) * R * c := by
  constructor
  · rw [slope]
    field_simp [gasConstantNonzero]
  · rw [intercept]
    field_simp [gasConstantNonzero]

/-- Exact Eq. (1) evaluation at Table 3's coded point `(0.8,-1,-1,0.5,1.6)`. -/
theorem enf_table3_exact_value :
    enfRSM (4 / 5) (-1) (-1) (1 / 2) (8 / 5) = 971727 / 10000 := by
  norm_num [enfRSM]

/-- Eq. (1) minus Table 3's repeated ENF prediction 97.43 is -0.2573. -/
theorem enf_table3_prediction_residual :
    enfRSM (4 / 5) (-1) (-1) (1 / 2) (8 / 5) - 9743 / 100 = -2573 / 10000 := by
  norm_num [enfRSM]

/-- Exact Eq. (2) evaluation at Table 3's coded point. -/
theorem rhb_table3_exact_value :
    rhbRSM (4 / 5) (-1) (-1) (1 / 2) (8 / 5) = 886661 / 10000 := by
  norm_num [rhbRSM]

/-- Eq. (2) minus Table 3's repeated RhB prediction 91.02 is -2.3539. -/
theorem rhb_table3_prediction_residual :
    rhbRSM (4 / 5) (-1) (-1) (1 / 2) (8 / 5) - 9102 / 100 = -23539 / 10000 := by
  norm_num [rhbRSM]

/-- The abstract's RhB `R² = 0.9999` exceeds the 0.9997 in Tables 1--2 by
0.0002. This is a displayed-value discrepancy, not a correction decision. -/
theorem abstract_table_rhb_r_squared_discrepancy :
    (9999 : ℚ) / 10000 - 9997 / 10000 = 1 / 5000 := by
  norm_num

/-- Table 2's ENF model and residual sums reconcile with its displayed total. -/
theorem enf_anova_total_reconciles :
    (789373 : ℚ) / 100 + 1024 / 100 = 790397 / 100 := by
  norm_num

/-- Table 2's RhB model plus residual is 5272.75, 0.01 below its printed
5272.76 corrected total. The theorem preserves, rather than hides, that gap. -/
theorem rhb_anova_total_discrepancy :
    (527107 : ℚ) / 100 + 168 / 100 + 1 / 100 = 527276 / 100 := by
  norm_num

/-- Table 2's ENF lack-of-fit plus pure error is 10.23, 0.01 below its
printed residual sum 10.24. -/
theorem enf_anova_residual_discrepancy :
    (704 : ℚ) / 100 + 319 / 100 + 1 / 100 = 1024 / 100 := by
  norm_num

/-- Table 2's RhB residual components reconcile exactly as displayed. -/
theorem rhb_anova_residual_reconciles :
    (37 : ℚ) / 100 + 131 / 100 = 168 / 100 := by
  norm_num

#print axioms removalPercent
#print axioms langmuirFreundlichCapacity
#print axioms redlichPetersonCapacity
#print axioms tothCapacity
#print axioms khanCapacity
#print axioms elovichIntegrated
#print axioms enfRSM
#print axioms rhbRSM
#print axioms removal_mass_balance
#print axioms batch_eq4_mass_balance
#print axioms removal_capacity_coupling
#print axioms langmuirFreundlich_n_one
#print axioms redlichPeterson_n_one
#print axioms toth_n_one
#print axioms khan_n_one
#print axioms source_pseudoSecond_eq14
#print axioms pseudoSecond_parameter_recovery
#print axioms elovich_log_combined
#print axioms elovich_parameter_recovery
#print axioms equilibriumRatio_mass_balance
#print axioms gibbs_vant_hoff_natural_log
#print axioms eq21_coefficient_recovery
#print axioms enf_table3_exact_value
#print axioms enf_table3_prediction_residual
#print axioms rhb_table3_exact_value
#print axioms rhb_table3_prediction_residual
#print axioms abstract_table_rhb_r_squared_discrepancy
#print axioms enf_anova_total_reconciles
#print axioms rhb_anova_total_discrepancy
#print axioms enf_anova_residual_discrepancy
#print axioms rhb_anova_residual_reconciles

end GeoLean.Dynamics.GrapheneOxideAdsorptionDiagnostics

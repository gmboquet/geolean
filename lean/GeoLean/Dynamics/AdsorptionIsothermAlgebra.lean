import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bounded algebra for experimental adsorption isotherms

Xunjun Chen, *Modeling of Experimental Adsorption Isotherm Data*, Information 6
(2015), 14--22, DOI `10.3390/info6010014`; original PDF SHA-256
`20585ef389e2ad0978cb66d6b98058d6fc30045374a551642adff6a805457411`.
The source anchors are physical page 3, Eqs. (1)--(3), and physical page 4,
Eqs. (4)--(5) and Table 2.

This module proves only conditional algebra for the source's empirical closures.
The isotherms are modeling premises, not consequences of batch depletion and not
proofs of monolayer adsorption, surface heterogeneity, or pore filling. Algebraic
equivalence of linearizations does not imply equality of estimates from different
least-squares objectives. No numerical fit or published table is reproduced.

Lean's real scalars represent numerical values in fixed, coherent units. For Eq.
(1), `C0` and `Ce` use the same concentration unit, `V` uses its matching volume,
and `m` uses adsorbent mass; positive physical mass is a modeling branch, while
the algebraic identity needs only `m ≠ 0`. For Freundlich, the unit of `KF`
depends on `n`; its positive numerical value and that of `Ce` presuppose declared
measurement units when logarithms are interpreted physically.

For Dubinin--Radushkevich, `CeRatio` below is the dimensionless numerical ratio
`Ce / Cref`. The source prints `1 + 1/Ce` but does not state `Cref`; using
`Cref = 1 mg P/L` recovers its numerical convention without claiming that the
article stated it. `RKj` is the gas constant in kJ/(mol K), namely the printed
`R` in J/(mol K) divided by 1000 J/kJ. Thus the potential is in kJ/mol and is
coherent with `KD` in mol²/kJ². No silent J-to-kJ conversion is performed.
-/

namespace GeoLean.Dynamics.AdsorptionIsothermAlgebra

/-- Eq. (1): batch solution-depletion capacity in coherent units. -/
noncomputable def batchDepletion (C0 Ce V m : ℝ) : ℝ := (C0 - Ce) * V / m

/-- Eq. (2): the two-parameter Langmuir empirical closure. -/
noncomputable def langmuirCapacity (qm KL Ce : ℝ) : ℝ :=
  qm * KL * Ce / (1 + KL * Ce)

/-- Eq. (3): the Freundlich empirical closure, using real `rpow` for `1/n`. -/
noncomputable def freundlichCapacity (KF n Ce : ℝ) : ℝ :=
  KF * Ce ^ (1 / n : ℝ)

/-- Eq. (5) on an explicit dimensionless-concentration and kJ/mol convention. -/
noncomputable def dubininPotentialKjPerMol (RKj T CeRatio : ℝ) : ℝ :=
  RKj * T * Real.log (1 + 1 / CeRatio)

/-- Eq. (4): the Dubinin--Radushkevich empirical closure. Here `KD` is Table
2's notation for `K_DR`, and `epsilon` is expressed in kJ/mol. -/
noncomputable def dubininCapacity (qs KD epsilon : ℝ) : ℝ :=
  qs * Real.exp (-KD * epsilon ^ 2)

/-- Eq. (1) gives an exact finite batch mass balance when adsorbent mass is
nonzero. Positivity is not needed for this algebraic statement. -/
theorem batchDepletion_mass_balance {C0 Ce V m : ℝ} (massNonzero : m ≠ 0) :
    m * batchDepletion C0 Ce V m = (C0 - Ce) * V := by
  unfold batchDepletion
  field_simp [massNonzero]

/-- Table 2, Langmuir type I. Every printed denominator is protected by its
corresponding nonzero premise. -/
theorem langmuir_typeI {Ce qe qm KL : ℝ}
    (capacityNonzero : qe ≠ 0) (maximumNonzero : qm ≠ 0)
    (affinityNonzero : KL ≠ 0) (_denominatorNonzero : 1 + KL * Ce ≠ 0)
    (isotherm : qe = langmuirCapacity qm KL Ce) :
    Ce / qe = 1 / (qm * KL) + Ce / qm := by
  rw [isotherm] at capacityNonzero ⊢
  unfold langmuirCapacity at capacityNonzero ⊢
  have concentrationNonzero : Ce ≠ 0 := by
    intro concentrationZero
    apply capacityNonzero
    simp [concentrationZero]
  field_simp [concentrationNonzero, capacityNonzero, maximumNonzero, affinityNonzero,
    _denominatorNonzero]

/-- Table 2, Langmuir type II. -/
theorem langmuir_typeII {Ce qe qm KL : ℝ}
    (concentrationNonzero : Ce ≠ 0) (_capacityNonzero : qe ≠ 0)
    (maximumNonzero : qm ≠ 0) (affinityNonzero : KL ≠ 0)
    (denominatorNonzero : 1 + KL * Ce ≠ 0)
    (isotherm : qe = langmuirCapacity qm KL Ce) :
    1 / qe = (1 / (qm * KL)) * (1 / Ce) + 1 / qm := by
  rw [isotherm]
  unfold langmuirCapacity
  field_simp [concentrationNonzero, maximumNonzero, affinityNonzero, denominatorNonzero]

/-- Table 2, Langmuir type III. -/
theorem langmuir_typeIII {Ce qe qm KL : ℝ}
    (concentrationNonzero : Ce ≠ 0) (affinityNonzero : KL ≠ 0)
    (denominatorNonzero : 1 + KL * Ce ≠ 0)
    (isotherm : qe = langmuirCapacity qm KL Ce) :
    qe = qm - (1 / KL) * (qe / Ce) := by
  rw [isotherm]
  unfold langmuirCapacity
  field_simp [concentrationNonzero, affinityNonzero, denominatorNonzero]
  ring

/-- Table 2, Langmuir type IV. -/
theorem langmuir_typeIV {Ce qe qm KL : ℝ}
    (concentrationNonzero : Ce ≠ 0) (denominatorNonzero : 1 + KL * Ce ≠ 0)
    (isotherm : qe = langmuirCapacity qm KL Ce) :
    qe / Ce = KL * qm - KL * qe := by
  rw [isotherm]
  unfold langmuirCapacity
  field_simp [concentrationNonzero, denominatorNonzero]
  ring

/-- For type I, slope `a = 1/qm` and intercept `c = 1/(qm*KL)` recover
`qm = 1/a` and `KL = a/c`. Nonzero slope and intercept protect both divisions. -/
theorem langmuir_typeI_parameter_recovery {qm KL a c : ℝ}
    (slopeNonzero : a ≠ 0) (interceptNonzero : c ≠ 0)
    (slope : a = 1 / qm) (intercept : c = 1 / (qm * KL)) :
    qm = 1 / a ∧ KL = a / c := by
  have maximumNonzero : qm ≠ 0 := by
    intro maximumZero
    apply slopeNonzero
    simp [slope, maximumZero]
  have affinityNonzero : KL ≠ 0 := by
    intro affinityZero
    apply interceptNonzero
    simp [intercept, affinityZero]
  constructor
  · rw [slope]
    field_simp [maximumNonzero]
  · rw [slope, intercept]
    field_simp [maximumNonzero, affinityNonzero]

/-- Table 2's Freundlich logarithmic form follows from Eq. (3) on the positive
real domain. The real-power logarithm rule is used, not natural-number power. -/
theorem freundlich_log_form {Ce qe KF n : ℝ}
    (concentrationPositive : 0 < Ce) (_capacityPositive : 0 < qe)
    (coefficientPositive : 0 < KF) (_intensityNonzero : n ≠ 0)
    (isotherm : qe = freundlichCapacity KF n Ce) :
    Real.log qe = Real.log KF + (1 / n) * Real.log Ce := by
  rw [isotherm]
  unfold freundlichCapacity
  rw [Real.log_mul (ne_of_gt coefficientPositive)
    (ne_of_gt (Real.rpow_pos_of_pos concentrationPositive (1 / n : ℝ))),
    Real.log_rpow concentrationPositive]

/-- Freundlich slope `a = 1/n` and intercept `c = log KF` recover `n = 1/a`
and `KF = exp c`. The slope must be nonzero and `KF` positive. -/
theorem freundlich_parameter_recovery {KF n a c : ℝ}
    (coefficientPositive : 0 < KF) (slopeNonzero : a ≠ 0)
    (slope : a = 1 / n) (intercept : c = Real.log KF) :
    n = 1 / a ∧ KF = Real.exp c := by
  have intensityNonzero : n ≠ 0 := by
    intro intensityZero
    apply slopeNonzero
    simp [slope, intensityZero]
  constructor
  · rw [slope]
    field_simp [intensityNonzero]
  · rw [intercept, Real.exp_log coefficientPositive]

/-- Positive concentration makes the argument of the D--R logarithm strictly
positive. Here `CeRatio = Ce/Cref`, so no dimensional quantity is logged. -/
theorem dubininPotential_log_argument_pos {CeRatio : ℝ}
    (concentrationPositive : 0 < CeRatio) : 0 < 1 + 1 / CeRatio := by
  have reciprocalPositive : 0 < 1 / CeRatio := one_div_pos.mpr concentrationPositive
  linarith

/-- Table 2's D--R logarithmic form follows from Eq. (4) for positive `qe` and
`qs`. The potential may be instantiated by `dubininPotentialKjPerMol`. -/
theorem dubinin_log_form {qe qs KD epsilon : ℝ}
    (_capacityPositive : 0 < qe) (saturationPositive : 0 < qs)
    (isotherm : qe = dubininCapacity qs KD epsilon) :
    Real.log qe = Real.log qs - KD * epsilon ^ 2 := by
  rw [isotherm]
  unfold dubininCapacity
  rw [Real.log_mul (ne_of_gt saturationPositive) (Real.exp_ne_zero _), Real.log_exp]
  ring

/-- D--R slope `a = -KD` and intercept `c = log qs` recover `KD = -a` and
`qs = exp c`; positive `qs` justifies the final exponential-logarithm step. -/
theorem dubinin_parameter_recovery {qs KD a c : ℝ}
    (saturationPositive : 0 < qs)
    (slope : a = -KD) (intercept : c = Real.log qs) :
    KD = -a ∧ qs = Real.exp c := by
  constructor
  · rw [slope]
    ring
  · rw [intercept, Real.exp_log saturationPositive]

#print axioms batchDepletion
#print axioms langmuirCapacity
#print axioms freundlichCapacity
#print axioms dubininPotentialKjPerMol
#print axioms dubininCapacity
#print axioms batchDepletion_mass_balance
#print axioms langmuir_typeI
#print axioms langmuir_typeII
#print axioms langmuir_typeIII
#print axioms langmuir_typeIV
#print axioms langmuir_typeI_parameter_recovery
#print axioms freundlich_log_form
#print axioms freundlich_parameter_recovery
#print axioms dubininPotential_log_argument_pos
#print axioms dubinin_log_form
#print axioms dubinin_parameter_recovery

end GeoLean.Dynamics.AdsorptionIsothermAlgebra

import Mathlib.Tactic

/-!
# Corrected Muskingum–Cunge–Todini coefficient algebra

E. Todini, *A mass conservative and water storage consistent variable
parameter Muskingum-Cunge approach*, HESS 11 (2007), physical pages 6–8,
together with the mandatory corrigendum on physical page 1 (printed page
1783).  The corrigendum's new-time numerator in `C1` is used throughout.

The first group proves the explicit outflow update from the variable-product
balance and the exact corrected-Eq. (52) coefficient-sum residual.  The second
group proves the steady-storage correction in Eqs. (39)–(44).  Every division
needed in a proof has an explicit nonzero premise.

No theorem asserts that the corrected coefficients sum to one, and no mass
conservation, numerical stability, Newton convergence, or replay claim is
made.  In particular, the residual theorem is a review-derived algebraic
identity, not a conservation law.
-/

namespace GeoLean.Dynamics.MuskingumCungeCoefficients

noncomputable section

/-- Eq. (34)/(36): explicit outflow from the two old/new storage products.
Here `a = kε` and `b = k(1-ε)`. -/
def variableProductOutflow
    (aOld aNew bOld bNew dt inflowNew inflowOld outflowOld : ℝ) : ℝ :=
  ((-2 * aNew + dt) / (2 * bNew + dt)) * inflowNew +
    ((2 * aOld + dt) / (2 * bNew + dt)) * inflowOld +
      ((2 * bOld - dt) / (2 * bNew + dt)) * outflowOld

/-- Corrigendum-corrected Eq. (52), `C1`.  Both numerator parameters are at
the new time. -/
def correctedC1 (cNew dNew : ℝ) : ℝ :=
  (-1 + cNew + dNew) / (1 + cNew + dNew)

/-- Corrigendum-corrected Eq. (52), `C2`. -/
def correctedC2 (cOld dOld cNew dNew : ℝ) : ℝ :=
  ((1 + cOld - dOld) / (1 + cNew + dNew)) * (cNew / cOld)

/-- Corrigendum-corrected Eq. (52), `C3`. -/
def correctedC3 (cOld dOld cNew dNew : ℝ) : ℝ :=
  ((1 - cOld + dOld) / (1 + cNew + dNew)) * (cNew / cOld)

/-- Eq. (53) with the corrigendum-corrected coefficients. -/
def correctedOutflow
    (cOld dOld cNew dNew inflowNew inflowOld outflowOld : ℝ) : ℝ :=
  correctedC1 cNew dNew * inflowNew +
    correctedC2 cOld dOld cNew dNew * inflowOld +
      correctedC3 cOld dOld cNew dNew * outflowOld

/-- Eq. (33) implies the explicit Eq. (34)/(36) update whenever its new-time
outflow denominator is nonzero. -/
theorem eq34_outflow_of_variable_product_balance
    (aOld aNew bOld bNew dt inflowNew inflowOld outflowOld outflowNew : ℝ)
    (denominatorNonzero : 2 * bNew + dt ≠ 0)
    (eq33 :
      (2 * bNew + dt) * outflowNew =
        (-2 * aNew + dt) * inflowNew + (2 * aOld + dt) * inflowOld +
          (2 * bOld - dt) * outflowOld) :
    outflowNew = variableProductOutflow
      aOld aNew bOld bNew dt inflowNew inflowOld outflowOld := by
  unfold variableProductOutflow
  calc
    outflowNew =
        ((-2 * aNew + dt) * inflowNew + (2 * aOld + dt) * inflowOld +
          (2 * bOld - dt) * outflowOld) / (2 * bNew + dt) := by
      apply (eq_div_iff denominatorNonzero).2
      linear_combination eq33
    _ = _ := by ring

/-- Clearing the two Eq. (52) denominators gives the exact corrected outflow
balance.  This is coefficient algebra only. -/
theorem corrected_eq52_outflow_balance
    (cOld dOld cNew dNew inflowNew inflowOld outflowOld : ℝ)
    (cOldNonzero : cOld ≠ 0)
    (newDenominatorNonzero : 1 + cNew + dNew ≠ 0) :
    (1 + cNew + dNew) * correctedOutflow
        cOld dOld cNew dNew inflowNew inflowOld outflowOld =
      (-1 + cNew + dNew) * inflowNew +
        ((1 + cOld - dOld) * (cNew / cOld)) * inflowOld +
          ((1 - cOld + dOld) * (cNew / cOld)) * outflowOld := by
  unfold correctedOutflow correctedC1 correctedC2 correctedC3
  field_simp [cOldNonzero, newDenominatorNonzero]

/-- The corrected Eq. (52) update is exactly the Eq. (34) update after the
Eq. (38) product substitutions.  Nonzero `dt`, `cOld`, and `cNew` are needed
for this equivalence in addition to the new-time denominator. -/
theorem corrected_eq52_matches_eq34
    (cOld dOld cNew dNew dt inflowNew inflowOld outflowOld : ℝ)
    (cOldNonzero : cOld ≠ 0) (cNewNonzero : cNew ≠ 0) (dtNonzero : dt ≠ 0)
    (newDenominatorNonzero : 1 + cNew + dNew ≠ 0) :
    correctedOutflow cOld dOld cNew dNew inflowNew inflowOld outflowOld =
      variableProductOutflow
        ((1 - dOld) * dt / (2 * cOld)) ((1 - dNew) * dt / (2 * cNew))
        ((1 + dOld) * dt / (2 * cOld)) ((1 + dNew) * dt / (2 * cNew))
        dt inflowNew inflowOld outflowOld := by
  have denominatorFactor :
      2 * ((1 + dNew) * dt / (2 * cNew)) + dt =
        dt * (1 + cNew + dNew) / cNew := by
    field_simp [cNewNonzero]
    ring
  have variableDenominatorNonzero :
      2 * ((1 + dNew) * dt / (2 * cNew)) + dt ≠ 0 := by
    rw [denominatorFactor]
    exact div_ne_zero (mul_ne_zero dtNonzero newDenominatorNonzero) cNewNonzero
  have c1Equality : correctedC1 cNew dNew =
      (-2 * ((1 - dNew) * dt / (2 * cNew)) + dt) /
        (2 * ((1 + dNew) * dt / (2 * cNew)) + dt) := by
    unfold correctedC1
    field_simp [cNewNonzero, dtNonzero, newDenominatorNonzero,
      variableDenominatorNonzero]
    ring_nf
    field_simp [newDenominatorNonzero]
    ring
  have c2Equality : correctedC2 cOld dOld cNew dNew =
      (2 * ((1 - dOld) * dt / (2 * cOld)) + dt) /
        (2 * ((1 + dNew) * dt / (2 * cNew)) + dt) := by
    unfold correctedC2
    field_simp [cOldNonzero, cNewNonzero, dtNonzero, newDenominatorNonzero,
      variableDenominatorNonzero]
    ring_nf
    field_simp [newDenominatorNonzero]
    ring
  have c3Equality : correctedC3 cOld dOld cNew dNew =
      (2 * ((1 + dOld) * dt / (2 * cOld)) - dt) /
        (2 * ((1 + dNew) * dt / (2 * cNew)) + dt) := by
    unfold correctedC3
    field_simp [cOldNonzero, cNewNonzero, dtNonzero, newDenominatorNonzero,
      variableDenominatorNonzero]
    ring_nf
    field_simp [newDenominatorNonzero]
    ring
  unfold correctedOutflow variableProductOutflow
  rw [c1Equality, c2Equality, c3Equality]

/-- Eq. (33), with Eq. (38) substituted, yields the corrigendum-corrected
Eqs. (52)–(53).  No coefficient-sum or conservation premise is used. -/
theorem corrected_eq52_outflow_of_variable_product_balance
    (cOld dOld cNew dNew dt inflowNew inflowOld outflowOld outflowNew : ℝ)
    (cOldNonzero : cOld ≠ 0) (cNewNonzero : cNew ≠ 0) (dtNonzero : dt ≠ 0)
    (newDenominatorNonzero : 1 + cNew + dNew ≠ 0)
    (eq33 :
      (2 * ((1 + dNew) * dt / (2 * cNew)) + dt) * outflowNew =
        (-2 * ((1 - dNew) * dt / (2 * cNew)) + dt) * inflowNew +
          (2 * ((1 - dOld) * dt / (2 * cOld)) + dt) * inflowOld +
            (2 * ((1 + dOld) * dt / (2 * cOld)) - dt) * outflowOld) :
    outflowNew = correctedOutflow
      cOld dOld cNew dNew inflowNew inflowOld outflowOld := by
  have denominatorFactor :
      2 * ((1 + dNew) * dt / (2 * cNew)) + dt =
        dt * (1 + cNew + dNew) / cNew := by
    field_simp [cNewNonzero]
    ring
  have denominatorNonzero :
      2 * ((1 + dNew) * dt / (2 * cNew)) + dt ≠ 0 := by
    rw [denominatorFactor]
    exact div_ne_zero (mul_ne_zero dtNonzero newDenominatorNonzero) cNewNonzero
  calc
    outflowNew = variableProductOutflow
        ((1 - dOld) * dt / (2 * cOld)) ((1 - dNew) * dt / (2 * cNew))
        ((1 + dOld) * dt / (2 * cOld)) ((1 + dNew) * dt / (2 * cNew))
        dt inflowNew inflowOld outflowOld :=
      eq34_outflow_of_variable_product_balance _ _ _ _ _ _ _ _ _
        denominatorNonzero eq33
    _ = correctedOutflow cOld dOld cNew dNew inflowNew inflowOld outflowOld :=
      (corrected_eq52_matches_eq34 cOld dOld cNew dNew dt inflowNew inflowOld
        outflowOld cOldNonzero cNewNonzero dtNonzero newDenominatorNonzero).symm

/-- The exact sum of the corrigendum-corrected Eq. (52) coefficients. -/
theorem corrected_eq52_coefficient_sum
    (cOld dOld cNew dNew : ℝ)
    (cOldNonzero : cOld ≠ 0)
    (newDenominatorNonzero : 1 + cNew + dNew ≠ 0) :
    correctedC1 cNew dNew + correctedC2 cOld dOld cNew dNew +
        correctedC3 cOld dOld cNew dNew =
      (-1 + cNew + dNew + 2 * cNew / cOld) / (1 + cNew + dNew) := by
  unfold correctedC1 correctedC2 correctedC3
  field_simp [cOldNonzero, newDenominatorNonzero]
  ring

/-- Review-derived exact residual for corrected Eq. (52).  It is generally
nonzero when the old and new Courant numbers differ. -/
theorem corrected_eq52_coefficient_sum_residual
    (cOld dOld cNew dNew : ℝ)
    (cOldNonzero : cOld ≠ 0)
    (newDenominatorNonzero : 1 + cNew + dNew ≠ 0) :
    correctedC1 cNew dNew + correctedC2 cOld dOld cNew dNew +
        correctedC3 cOld dOld cNew dNew - 1 =
      2 * (cNew - cOld) / (cOld * (1 + cNew + dNew)) := by
  unfold correctedC1 correctedC2 correctedC3
  field_simp [cOldNonzero, newDenominatorNonzero]
  ring

/-- Under the same nonzero premises, the residual vanishes exactly when the
old and new Courant numbers agree.  This characterizes the residual; it does
not assert a general unit coefficient sum. -/
theorem corrected_eq52_coefficient_sum_residual_eq_zero_iff
    (cOld cNew dNew : ℝ)
    (cOldNonzero : cOld ≠ 0)
    (newDenominatorNonzero : 1 + cNew + dNew ≠ 0) :
    2 * (cNew - cOld) / (cOld * (1 + cNew + dNew)) = 0 ↔ cNew = cOld := by
  constructor
  · intro residualZero
    have denominatorNonzero : cOld * (1 + cNew + dNew) ≠ 0 :=
      mul_ne_zero cOldNonzero newDenominatorNonzero
    have numeratorZero : 2 * (cNew - cOld) = 0 := by
      rcases div_eq_zero_iff.1 residualZero with numeratorZero | denominatorZero
      · exact numeratorZero
      · exact (denominatorNonzero denominatorZero).elim
    linarith
  · intro equalCourant
    rw [equalCourant]
    simp

/-- Eq. (39): storage after substituting the original MC products. -/
def originalStorage (dt c d inflow outflow : ℝ) : ℝ :=
  (dt / c) * ((1 - d) / 2) * inflow + (dt / c) * ((1 + d) / 2) * outflow

/-- Eqs. (39)–(40): exact steady-plus-unsteady storage decomposition. -/
theorem eq39_eq40_storage_decomposition
    (dt c d inflow outflow : ℝ) (cNonzero : c ≠ 0) :
    originalStorage dt c d inflow outflow =
      (dt / c) * ((outflow + inflow) / 2) +
        (dt * d / c) * ((outflow - inflow) / 2) := by
  unfold originalStorage
  field_simp [cNonzero]
  ring

/-- At steady flow `I = O = Q`, the unsteady term vanishes in Eqs. (39)–(40). -/
theorem eq39_steady_storage
    (dt c d discharge : ℝ) (cNonzero : c ≠ 0) :
    originalStorage dt c d discharge discharge = (dt / c) * discharge := by
  rw [eq39_eq40_storage_decomposition dt c d discharge discharge cNonzero]
  ring

/-- Eq. (41) from `Q = A v`, `S = A Δx`, and `k* = Δx/v`. -/
theorem eq41_steady_storage
    (storage area reachLength discharge velocity kStar : ℝ)
    (velocityNonzero : velocity ≠ 0)
    (dischargeDefinition : discharge = area * velocity)
    (storageDefinition : storage = area * reachLength)
    (kStarDefinition : kStar = reachLength / velocity) :
    storage = (discharge / velocity) * reachLength ∧ storage = kStar * discharge := by
  constructor
  · rw [storageDefinition, dischargeDefinition]
    field_simp [velocityNonzero]
  · rw [storageDefinition, kStarDefinition, dischargeDefinition]
    field_simp [velocityNonzero]

/-- With `Q = A v`, the stated `β = c/v` is the paper's later `β = cA/Q`.
Nonzero area and velocity make both the discharge and the denominator nonzero. -/
theorem beta_eq_celerity_mul_area_div_discharge
    (beta celerity area discharge velocity : ℝ)
    (areaNonzero : area ≠ 0) (velocityNonzero : velocity ≠ 0)
    (dischargeDefinition : discharge = area * velocity)
    (betaDefinition : beta = celerity / velocity) :
    discharge ≠ 0 ∧ beta = celerity * area / discharge := by
  have dischargeNonzero : discharge ≠ 0 := by
    rw [dischargeDefinition]
    exact mul_ne_zero areaNonzero velocityNonzero
  constructor
  · exact dischargeNonzero
  · rw [betaDefinition, dischargeDefinition]
    field_simp [areaNonzero, velocityNonzero]

/-- Eq. (42) in corrected form: `k* = β k` for `k = Δx/c`, `k* = Δx/v`,
and `β = c/v`.  No inequality between `c` and `v` is inferred. -/
theorem eq42_travelTime_correction
    (reachLength celerity velocity k kStar beta : ℝ)
    (celerityNonzero : celerity ≠ 0) (velocityNonzero : velocity ≠ 0)
    (kDefinition : k = reachLength / celerity)
    (kStarDefinition : kStar = reachLength / velocity)
    (betaDefinition : beta = celerity / velocity) :
    kStar = beta * k := by
  rw [kDefinition, kStarDefinition, betaDefinition]
  field_simp [celerityNonzero, velocityNonzero]

/-- Eq. (43): scaling both `C` and `D` by the same nonzero `β` preserves the
unsteady storage coefficient. -/
theorem eq43_unsteady_storage_coefficient_preserved
    (dt c d beta : ℝ) (cNonzero : c ≠ 0) (betaNonzero : beta ≠ 0) :
    dt * (d / beta) / (c / beta) = dt * d / c := by
  field_simp [cNonzero, betaNonzero]

/-- Eq. (44): the corrected old/new product parameters follow by substituting
`C* = C/β` and `D* = D/β`. -/
theorem eq44_corrected_product_parameters
    (dt c d beta : ℝ) (cNonzero : c ≠ 0) (betaNonzero : beta ≠ 0) :
    (1 - d / beta) * dt / (2 * (c / beta)) = (beta - d) * dt / (2 * c) ∧
      (1 + d / beta) * dt / (2 * (c / beta)) = (beta + d) * dt / (2 * c) := by
  constructor <;> field_simp [cNonzero, betaNonzero]

/-- The corrected steady-storage expression equals Eq. (41)'s `k* Q`.
The hypotheses include the original Courant definition `C = c Δt/Δx`,
`β = c/v`, `Q = A v`, and `S = A Δx`; `D*` therefore drops out at steady flow. -/
theorem corrected_steady_storage_eq41
    (storage area reachLength discharge velocity celerity dt c d beta kStar : ℝ)
    (areaNonzero : area ≠ 0) (velocityNonzero : velocity ≠ 0)
    (celerityNonzero : celerity ≠ 0) (reachLengthNonzero : reachLength ≠ 0)
    (dtNonzero : dt ≠ 0)
    (dischargeDefinition : discharge = area * velocity)
    (storageDefinition : storage = area * reachLength)
    (courantDefinition : c = celerity * dt / reachLength)
    (betaDefinition : beta = celerity / velocity)
    (kStarDefinition : kStar = reachLength / velocity) :
    originalStorage dt (c / beta) (d / beta) discharge discharge = storage ∧
      storage = kStar * discharge := by
  have cNonzero : c ≠ 0 := by
    rw [courantDefinition]
    exact div_ne_zero (mul_ne_zero celerityNonzero dtNonzero) reachLengthNonzero
  have betaNonzero : beta ≠ 0 := by
    rw [betaDefinition]
    exact div_ne_zero celerityNonzero velocityNonzero
  have correctedSteady :
      originalStorage dt (c / beta) (d / beta) discharge discharge =
        (reachLength / velocity) * discharge := by
    rw [eq39_steady_storage dt (c / beta) (d / beta) discharge
      (div_ne_zero cNonzero betaNonzero)]
    rw [courantDefinition, betaDefinition]
    field_simp [celerityNonzero, velocityNonzero, reachLengthNonzero, dtNonzero]
  constructor
  · rw [correctedSteady, storageDefinition, dischargeDefinition]
    field_simp [velocityNonzero]
  · exact (eq41_steady_storage storage area reachLength discharge velocity kStar
      velocityNonzero dischargeDefinition storageDefinition kStarDefinition).2

#print axioms eq34_outflow_of_variable_product_balance
#print axioms corrected_eq52_outflow_balance
#print axioms corrected_eq52_matches_eq34
#print axioms corrected_eq52_outflow_of_variable_product_balance
#print axioms corrected_eq52_coefficient_sum
#print axioms corrected_eq52_coefficient_sum_residual
#print axioms corrected_eq52_coefficient_sum_residual_eq_zero_iff
#print axioms eq39_eq40_storage_decomposition
#print axioms eq39_steady_storage
#print axioms eq41_steady_storage
#print axioms beta_eq_celerity_mul_area_div_discharge
#print axioms eq42_travelTime_correction
#print axioms eq43_unsteady_storage_coefficient_preserved
#print axioms eq44_corrected_product_parameters
#print axioms corrected_steady_storage_eq41

end

end GeoLean.Dynamics.MuskingumCungeCoefficients

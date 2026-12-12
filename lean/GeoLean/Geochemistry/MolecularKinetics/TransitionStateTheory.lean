import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
Transition-state rates from a common saddle or a nonrecrossing dividing surface. Barrier and
thermal energy use the same units.
-/

namespace GeoLean.Geochemistry.MolecularKinetics

/-- Elementary transition-state rate at the supplied activation free energy.
    The prefactor includes the transmission coefficient when one is used. -/
noncomputable def transitionRate (prefactor thermalEnergy barrier : ℝ) : ℝ :=
  prefactor * Real.exp (-barrier / thermalEnergy)

theorem transitionRate_pos {prefactor thermalEnergy barrier : ℝ}
    (positive : 0 < prefactor) :
    0 < transitionRate prefactor thermalEnergy barrier :=
  mul_pos positive (Real.exp_pos _)

theorem transitionRate_lt_of_barrier_lt {prefactor thermalEnergy lower higher : ℝ}
    (positivePrefactor : 0 < prefactor) (positiveThermalEnergy : 0 < thermalEnergy)
    (ordered : lower < higher) :
    transitionRate prefactor thermalEnergy higher < transitionRate prefactor thermalEnergy lower := by
  unfold transitionRate
  exact mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (neg_lt_neg ordered) positiveThermalEnergy))
    positivePrefactor

/-- With a common saddle and prefactor, the reversal work is the energy
    difference between the product and reactant in the given standard state. -/
theorem common_saddle_detailed_balance (prefactor : ℝ) {thermalEnergy : ℝ}
    (nonzero : thermalEnergy ≠ 0) (reactant saddle product : ℝ) :
    transitionRate prefactor thermalEnergy (saddle - reactant) =
      transitionRate prefactor thermalEnergy (saddle - product) *
        Real.exp (-(product - reactant) / thermalEnergy) := by
  unfold transitionRate
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  field_simp
  ring

#print axioms transitionRate_pos
#print axioms transitionRate_lt_of_barrier_lt
#print axioms common_saddle_detailed_balance

end GeoLean.Geochemistry.MolecularKinetics

namespace GeoLean.Geochemistry.XiaoMolecularDerivations

/-- Felipe et al., pp. 487–488, Eqs. 4–11. Rate is passage across a nonrecrossing
dividing surface. Partition densities have the same volume normalization as the
concentrations. The translational-mode flux is Eq. 10. No initial-value problem is
needed to infer this bimolecular rate coefficient at fixed positive temperature. -/
theorem orbital_rate_from_transition_flux
    {x z complex rate flux frequency qX qZ qStable qTrans thermal planck barrier : ℝ}
    (hx : 0 < x) (hz : 0 < z) (_qXpos : 0 < qX) (_qZpos : 0 < qZ)
    (_thermalPos : 0 < thermal) (_planckPos : 0 < planck)
    (massAction : flux = rate * (x * z))
    (crossing : flux = frequency * complex)
    (equilibrium : complex = (x * z) * ((qStable * qTrans) / (qX * qZ)) *
      Real.exp (-barrier / thermal))
    (translationalFlux : frequency * qTrans = thermal / planck) :
    rate = (thermal / planck) * (qStable / (qX * qZ)) * Real.exp (-barrier / thermal) := by
  apply mul_right_cancel₀ (mul_pos hx hz).ne'
  calc
    rate * (x * z) = frequency * complex := massAction.symm.trans crossing
    _ = (frequency * qTrans) * (qStable / (qX * qZ)) * Real.exp (-barrier / thermal) *
        (x * z) := by rw [equilibrium]; ring
    _ = _ := by rw [translationalFlux]

#print axioms orbital_rate_from_transition_flux

end GeoLean.Geochemistry.XiaoMolecularDerivations

namespace GeoLean.Geochemistry.MolecularKinetics

/-- Propagate simultaneous barrier and prefactor uncertainty without assuming
independence. At a common positive thermal energy, the factor multiplying a
reference rate is a prefactor ratio times a Boltzmann factor. -/
theorem transition_rate_ratio_enclosure
    {A B thermal reference actual lower upper radius : ℝ}
    (_base : 0 < A) (temp : 0 < thermal) (positive : 0 ≤ lower)
    (small : lower ≤ B / A) (large : B / A ≤ upper)
    (error : |actual - reference| ≤ radius) :
    let factor := transitionRate B thermal actual / transitionRate A thermal reference
    lower * Real.exp (-radius / thermal) ≤ factor ∧
      factor ≤ upper * Real.exp (radius / thermal) := by
  have decompose : transitionRate B thermal actual / transitionRate A thermal reference =
      (B / A) * Real.exp ((reference - actual) / thermal) := by
    unfold transitionRate
    rw [show (reference - actual) / thermal = -actual / thermal - -reference / thermal by ring,
      Real.exp_sub, div_mul_div_comm]
  obtain ⟨e1,e2⟩ := abs_le.mp error
  dsimp only
  rw [decompose]
  constructor
  · exact mul_le_mul small (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (by linarith) temp.le)) (Real.exp_pos _).le (positive.trans small)
  · exact mul_le_mul large (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (by linarith) temp.le)) (Real.exp_pos _).le (positive.trans (small.trans large))

/-- Ch. 14, Table 3. Endpoint rounding for the MT predictions at 293 and
298 K, linear interpolation to 296 K and the Saueressig et al. two-sigma
range together give this lower bound on the discrepancy in per mille. -/
theorem methane_oh_interpolation_gap {low high laboratory : ℝ}
    (at293 : |low - 5| ≤ 0.05) (at298 : |high - 5| ≤ 0.05)
    (at296 : |laboratory - 1.0039| ≤ 0.0004) :
    0.65 ≤ ((298-296) * low + (296-293) * high) / (298-293) -
      1000 * (laboratory - 1) := by
  linarith [(abs_le.mp at293).1, (abs_le.mp at298).1, (abs_le.mp at296).2]

/-- The same two-point test gives a necessary size of the quadratic term
for a smooth interpolation with a constant second derivative. The parameter
c is half that derivative, expressed in per mille per kelvin squared. -/
theorem methane_oh_curvature_required {low high laboratory c : ℝ}
    (at293 : |low - 5| ≤ 0.05) (at298 : |high - 5| ≤ 0.05)
    (at296 : |laboratory - 1.0039| ≤ 0.0004)
    (matchAt296 : 1000 * (laboratory - 1) =
      (2 * low + 3 * high) / 5 + c * (296 - 293) * (296 - 298)) :
    13 / 120 ≤ c := by
  linarith [methane_oh_interpolation_gap at293 at298 at296]

/-- Kubicki, Xiao and Lasaga (1993), p. 3852. Apply the two displayed
definitions to the same partition-function ratio, with one common
temperature-independent prefactor (including degeneracies) and an
activation energy in kelvin. All reported K and k values permit independent
rounding in their last digit. The small observed growth bounds E₀/k_B. -/
theorem printed_silicon_rate_bound {k₃ k₅ K₃ K₅ A E : ℝ}
    (low₃ : 7.75e-8 ≤ k₃) (high₅ : k₅ ≤ 6.85e-4)
    (highK₃ : K₃ ≤ 7.85e-12) (lowK₅ : 4.05e-8 ≤ K₅)
    (positive : 0 < K₃)
    (first : k₃ = A*300*K₃*Real.exp (-E/300))
    (second : k₅ = A*500*K₅*Real.exp (-E/500)) :
    E < 21 := by
  have growth : k₃ * (500*K₅) * Real.exp (E/750) = k₅ * (300*K₃) := by
    rw [first,second]
    calc
      _ = A*300*K₃*(500*K₅)*(Real.exp (-E/300) * Real.exp (E/750)) := by ring
      _ = _ := by
        rw [← Real.exp_add, show -E/300 + E/750 = -E/500 by ring]
        ring
  by_contra! bad
  have ratio : 1.028 ≤ Real.exp (E/750) := by linarith [Real.add_one_le_exp (E/750)]
  have lower : 7.75e-8 * (500 * 4.05e-8) * 1.028 ≤ k₃ * (500*K₅) * Real.exp (E/750) := by
    have : 0 ≤ k₃ := by linarith
    have : 0 ≤ K₅ := by linarith
    gcongr
  have upper : k₅ * (300*K₃) ≤ 6.85e-4 * (300 * 7.85e-12) := by
    apply le_trans (mul_le_mul_of_nonneg_right high₅ (by positivity : 0 ≤ 300*K₃))
    gcongr
  linarith

/-- At 300 K, even a conservative 21 K upper bound on the reduced
activation energy forces a very small frequency prefactor A in s⁻¹ K⁻¹.
In particular this excludes k_B/h times a unit degeneracy ratio. -/
theorem printed_silicon_prefactor_bound {k₃ K₃ A E : ℝ}
    (upper : k₃ ≤ 7.85e-8) (lower : 7.75e-12 ≤ K₃) (small : E < 21)
    (rate : k₃ = A*300*K₃*Real.exp (-E/300)) :
    A < 37 := by
  by_contra! bad
  have factor : 0.93 ≤ Real.exp (-E/300) := by linarith [Real.add_one_le_exp (-E/300)]
  have estimate : 37*300*7.75e-12*0.93 ≤ A*300*K₃*Real.exp (-E/300) := by
    have : 0 ≤ A := by linarith
    have : 0 ≤ K₃ := by linarith
    gcongr
  linarith

#print axioms printed_silicon_rate_bound
#print axioms printed_silicon_prefactor_bound
#print axioms transition_rate_ratio_enclosure
#print axioms methane_oh_interpolation_gap
#print axioms methane_oh_curvature_required

end GeoLean.Geochemistry.MolecularKinetics

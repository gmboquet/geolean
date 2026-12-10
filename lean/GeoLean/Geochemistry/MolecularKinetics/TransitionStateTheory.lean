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

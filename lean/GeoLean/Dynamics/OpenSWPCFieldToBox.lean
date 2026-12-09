import GeoLean.Continuum.LocalFieldToBoxBalance
import Mathlib.Tactic

/-!
# OpenSWPC equation (1) to a three-dimensional momentum box

Maeda et al. (2017), *OpenSWPC*, original PDF SHA-256
`7acd12e2ae27e6b7193ff4c59f1c6d1417c5673273c2c54f5a9e64380ab29770`,
physical page 3, Eq. (1): `ρ ∂ₜvᵢ = ∑ⱼ ∂ⱼσᵢⱼ + fᵢ`, with model dimension
`N_D = 2` or `3`. This module selects one velocity component and the paper's
described 3-D Cartesian case. The `stress` vector is one row of `σ`, and the
flux in the generic control-volume theorem is `-stress`, because outward
stress traction enters the momentum ledger with the opposite sign to the
paper's positive stress divergence.

Density has kg/m³, velocity-rate has m/s², stress has Pa, and body-force
density has N/m³. The theorem assumes static spatial density, the paper's
pointwise Eq. (1), stress regularity, and integrability. It does not prove
the generalized-Zener constitutive law in Eqs. (2)–(6), staggered-grid
discretization, boundary regime or published numerical accuracy. The box
must lie within a region where the assumed stress continuity and derivative
conditions hold; material interfaces need separate jump conditions.
-/

namespace GeoLean.Dynamics.OpenSWPCFieldToBox

open GeoLean.Continuum.LocalFieldToBoxBalance
open MeasureTheory Set Finset

/-- Integrate the original paper's Eq. (1) for one momentum component over
a fixed 3-D Cartesian box. The face integrals are the signed stress-traction
contribution. -/
theorem three_dimensional_momentum_box_of_paper_eq1
    (lower upper : Fin 3 → ℝ) (bounds : lower ≤ upper)
    (density velocityRate bodyForce : (Fin 3 → ℝ) → ℝ)
    (stress : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (stressJacobian : (Fin 3 → ℝ) →
      ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)))
    (exceptionSet : Set (Fin 3 → ℝ))
    (exceptionsCountable : exceptionSet.Countable)
    (stressContinuous : ContinuousOn stress (Icc lower upper))
    (stressDerivative : ∀ x ∈
      (Set.pi univ fun j => Ioo (lower j) (upper j)) \ exceptionSet,
      HasFDerivAt stress (stressJacobian x) x)
    (momentumRateIntegrable : IntegrableOn
      (fun x => density x * velocityRate x) (Icc lower upper))
    (stressDivergenceIntegrable : IntegrableOn
      (fun x => ∑ j, stressJacobian x (Pi.single j 1) j)
      (Icc lower upper))
    (paperEq1 : ∀ x ∈ Icc lower upper,
      density x * velocityRate x =
        (∑ j, stressJacobian x (Pi.single j 1) j) + bodyForce x) :
    (∫ x in Icc lower upper, density x * velocityRate x) +
      ∑ j : Fin 3,
        ((∫ x in Icc (lower ∘ j.succAbove) (upper ∘ j.succAbove),
            -stress (j.insertNth (upper j) x) j) -
          ∫ x in Icc (lower ∘ j.succAbove) (upper ∘ j.succAbove),
            -stress (j.insertNth (lower j) x) j) =
      ∫ x in Icc lower upper, bodyForce x := by
  have hFluxContinuous :
      ContinuousOn (fun x j => -stress x j) (Icc lower upper) := by
    simpa only [Pi.neg_apply] using stressContinuous.neg
  have hFluxDerivative : ∀ x ∈
      (Set.pi univ fun j => Ioo (lower j) (upper j)) \ exceptionSet,
      HasFDerivAt (fun y j => -stress y j) (-stressJacobian x) x := by
    intro x hx
    simpa only [Pi.neg_apply] using (stressDerivative x hx).neg
  have hFluxDivergenceIntegrable : IntegrableOn
      (fun x => ∑ j, (-stressJacobian x) (Pi.single j 1) j)
      (Icc lower upper) := by
    have hNeg :
        (fun x => ∑ j, (-stressJacobian x) (Pi.single j 1) j) =
          fun x => -(∑ j, stressJacobian x (Pi.single j 1) j) := by
      funext x
      simp
    rw [hNeg]
    exact stressDivergenceIntegrable.neg
  have hLocal : ∀ x ∈ Icc lower upper,
      density x * velocityRate x +
        (∑ j, (-stressJacobian x) (Pi.single j 1) j) =
      bodyForce x := by
    intro x hx
    have h := paperEq1 x hx
    simp only [ContinuousLinearMap.neg_apply, Pi.neg_apply,
      Finset.sum_neg_distrib] 
    linarith
  exact box_balance_of_local_conservation lower upper bounds
    (fun x => density x * velocityRate x) bodyForce
    (fun x j => -stress x j) (fun x => -stressJacobian x)
    exceptionSet exceptionsCountable hFluxContinuous hFluxDerivative
    momentumRateIntegrable hFluxDivergenceIntegrable hLocal

#print axioms three_dimensional_momentum_box_of_paper_eq1

end GeoLean.Dynamics.OpenSWPCFieldToBox

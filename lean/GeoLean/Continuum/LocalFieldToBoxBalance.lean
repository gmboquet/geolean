import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Tactic

/-!
# Local conservation on a finite-dimensional rectangular control volume

The divergence theorem turns a local conservation law into a control-volume
balance. The flux can represent mass, a momentum component, energy, charge,
or a chemical species. The local physical law, domain, regularity and
integrability remain explicit hypotheses. This module proves the mathematical
bridge, not a paper's constitutive closure or numerical convergence.
-/

namespace GeoLean.Continuum.LocalFieldToBoxBalance

open Set Finset MeasureTheory
open scoped Interval

/-- An `n + 1` dimensional local storage-plus-divergence law integrates to
the sum of outward face fluxes on a rectangular control volume. The countable
exception set permits isolated failures of differentiability. -/
theorem box_balance_of_local_conservation
    {n : ℕ} (a b : Fin (n + 1) → ℝ) (hBounds : a ≤ b)
    (storageRate source : (Fin (n + 1) → ℝ) → ℝ)
    (flux : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (fluxJacobian : (Fin (n + 1) → ℝ) →
      ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)))
    (exceptionSet : Set (Fin (n + 1) → ℝ))
    (hExceptions : exceptionSet.Countable)
    (hFluxContinuous : ContinuousOn flux (Icc a b))
    (hFluxDerivative : ∀ x ∈
      (Set.pi univ fun i => Ioo (a i) (b i)) \ exceptionSet,
      HasFDerivAt flux (fluxJacobian x) x)
    (hStorageIntegrable : IntegrableOn storageRate (Icc a b))
    (hDivergenceIntegrable : IntegrableOn
      (fun x => ∑ i, fluxJacobian x (Pi.single i 1) i) (Icc a b))
    (hLocalLaw : ∀ x ∈ Icc a b,
      storageRate x + ∑ i, fluxJacobian x (Pi.single i 1) i = source x) :
    (∫ x in Icc a b, storageRate x) +
      ∑ i : Fin (n + 1),
        ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            flux (i.insertNth (b i) x) i) -
          ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            flux (i.insertNth (a i) x) i) =
      ∫ x in Icc a b, source x := by
  have hDivergence := integral_divergence_of_hasFDerivAt_off_countable
    a b hBounds flux fluxJacobian exceptionSet hExceptions hFluxContinuous
    hFluxDerivative hDivergenceIntegrable
  have hIntegratedLaw :
      (∫ x in Icc a b,
        storageRate x + ∑ i, fluxJacobian x (Pi.single i 1) i) =
          ∫ x in Icc a b, source x :=
    setIntegral_congr_fun measurableSet_Icc hLocalLaw
  rw [MeasureTheory.integral_add hStorageIntegrable hDivergenceIntegrable,
    hDivergence] at hIntegratedLaw
  exact hIntegratedLaw

/-- The exact fields and analytic premises for one rectangular control volume.
This packages a paper-specific local law without asserting that its flux or
source follows from conservation alone. -/
structure BoxLaw (n : ℕ) where
  lower : Fin (n + 1) → ℝ
  upper : Fin (n + 1) → ℝ
  storageRate : (Fin (n + 1) → ℝ) → ℝ
  source : (Fin (n + 1) → ℝ) → ℝ
  flux : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ
  fluxJacobian : (Fin (n + 1) → ℝ) →
    ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ))
  exceptionSet : Set (Fin (n + 1) → ℝ)

variable {n : ℕ}

/-- The analytic and physical conditions needed to integrate a box law. -/
structure BoxLaw.Valid (law : BoxLaw n) : Prop where
  bounds : law.lower ≤ law.upper
  exceptionsCountable : law.exceptionSet.Countable
  fluxContinuous : ContinuousOn law.flux (Icc law.lower law.upper)
  fluxDerivative : ∀ x ∈
    (Set.pi univ fun i => Ioo (law.lower i) (law.upper i)) \ law.exceptionSet,
    HasFDerivAt law.flux (law.fluxJacobian x) x
  storageIntegrable : IntegrableOn law.storageRate (Icc law.lower law.upper)
  divergenceIntegrable : IntegrableOn
    (fun x => ∑ i, law.fluxJacobian x (Pi.single i 1) i)
    (Icc law.lower law.upper)
  localLaw : ∀ x ∈ Icc law.lower law.upper,
    law.storageRate x + ∑ i, law.fluxJacobian x (Pi.single i 1) i = law.source x

noncomputable def BoxLaw.storageIntegral (law : BoxLaw n) : ℝ :=
  ∫ x in Icc law.lower law.upper, law.storageRate x

noncomputable def BoxLaw.boundaryFlux (law : BoxLaw n) : ℝ :=
  ∑ i : Fin (n + 1),
    ((∫ x in Icc (law.lower ∘ i.succAbove) (law.upper ∘ i.succAbove),
        law.flux (i.insertNth (law.upper i) x) i) -
      ∫ x in Icc (law.lower ∘ i.succAbove) (law.upper ∘ i.succAbove),
        law.flux (i.insertNth (law.lower i) x) i)

noncomputable def BoxLaw.sourceIntegral (law : BoxLaw n) : ℝ :=
  ∫ x in Icc law.lower law.upper, law.source x

/-- The exact balance carried by a source-specific box model. -/
theorem BoxLaw.exact_balance (law : BoxLaw n) (valid : law.Valid) :
    law.storageIntegral + law.boundaryFlux = law.sourceIntegral := by
  exact box_balance_of_local_conservation law.lower law.upper valid.bounds
    law.storageRate law.source law.flux law.fluxJacobian law.exceptionSet
    valid.exceptionsCountable valid.fluxContinuous valid.fluxDerivative
    valid.storageIntegrable valid.divergenceIntegrable valid.localLaw

#print axioms box_balance_of_local_conservation
#print axioms BoxLaw.exact_balance

end GeoLean.Continuum.LocalFieldToBoxBalance

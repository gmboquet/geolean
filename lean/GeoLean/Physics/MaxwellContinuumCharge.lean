import GeoLean.Continuum.LocalFieldToBoxBalance
import Mathlib.Tactic

/-!
# Continuous three-dimensional Maxwell charge balance

The spatial derivative of Ampère–Maxwell's law is combined with Gauss's
electric law. The divergence of a magnetic curl vanishes when the relevant
mixed spatial derivatives commute. The theorem does not assume charge
continuity: it derives it from those two Maxwell relations and regularity.

`displacementTimeJacobian i j` denotes `∂ⱼ∂ₜDᵢ`,
`currentJacobian i j` denotes `∂ⱼJᵢ`, and
`magneticSecond i j k` denotes `∂ₖ∂ⱼHᵢ`. The law applies to the selected
free-charge and free-current convention in a Cartesian SI frame. Material
constitutive relations, boundaries, weak fields and interchange of temporal
with spatial derivatives are separate source-specific obligations.
-/

namespace GeoLean.Physics.MaxwellContinuumCharge

open Finset
open GeoLean.Continuum.LocalFieldToBoxBalance
open MeasureTheory Set

abbrev Axis := Fin 3

/-- Spatial derivative `∂ⱼ(curl H)ᵢ`, using the right-handed Cartesian curl. -/
def curlSpatialDerivative (magneticSecond : Axis → Axis → Axis → ℝ)
    (component direction : Axis) : ℝ :=
  if component = 0 then
    magneticSecond 2 1 direction - magneticSecond 1 2 direction
  else if component = 1 then
    magneticSecond 0 2 direction - magneticSecond 2 0 direction
  else
    magneticSecond 1 0 direction - magneticSecond 0 1 direction

def divergenceCurl (magneticSecond : Axis → Axis → Axis → ℝ) : ℝ :=
  ∑ i, curlSpatialDerivative magneticSecond i i

/-- The three-dimensional `div(curl H) = 0` identity follows from commuting
mixed spatial derivatives, rather than being added as a physical axiom. -/
theorem divergence_curl_zero
    (magneticSecond : Axis → Axis → Axis → ℝ)
    (mixed : ∀ component i j,
      magneticSecond component i j = magneticSecond component j i) :
    divergenceCurl magneticSecond = 0 := by
  have hExpand : divergenceCurl magneticSecond =
      (magneticSecond 2 1 0 - magneticSecond 1 2 0) +
      (magneticSecond 0 2 1 - magneticSecond 2 0 1) +
      (magneticSecond 1 0 2 - magneticSecond 0 1 2) := by
    simp [divergenceCurl, curlSpatialDerivative, Fin.sum_univ_succ]
    ring
  rw [hExpand, mixed 2 1 0, mixed 1 2 0, mixed 0 2 1]
  ring

/-- Differentiated Ampère–Maxwell plus the time derivative of Gauss's law
imply local free-charge continuity `∂ₜρ + div J = 0`. The Gauss-time premise
states the needed time/spatial derivative interchange explicitly. -/
theorem charge_continuity_of_ampere_and_gauss
    (chargeRate : ℝ)
    (displacementTimeJacobian currentJacobian : Axis → Axis → ℝ)
    (magneticSecond : Axis → Axis → Axis → ℝ)
    (mixed : ∀ component i j,
      magneticSecond component i j = magneticSecond component j i)
    (ampereSpatialDerivative : ∀ component direction,
      displacementTimeJacobian component direction +
        currentJacobian component direction =
          curlSpatialDerivative magneticSecond component direction)
    (gaussTimeDerivative :
      chargeRate = ∑ i, displacementTimeJacobian i i) :
    chargeRate + (∑ i, currentJacobian i i) = 0 := by
  calc
    chargeRate + (∑ i, currentJacobian i i) =
        ∑ i, (displacementTimeJacobian i i +
          currentJacobian i i) := by
      rw [gaussTimeDerivative, sum_add_distrib]
    _ = divergenceCurl magneticSecond := by
      unfold divergenceCurl
      apply sum_congr rfl
      intro i _
      exact ampereSpatialDerivative i i
    _ = 0 := divergence_curl_zero magneticSecond mixed

/-- Compose the Maxwell charge-continuity derivation with the rectangular
divergence theorem. The result is the integrated free-charge balance on a
fixed three-dimensional Cartesian box. Analytic conditions on current and
the chosen box remain explicit, including material-interface regularity. -/
theorem charge_box_balance_of_ampere_and_gauss
    (lower upper : Axis → ℝ) (bounds : lower ≤ upper)
    (chargeRate : (Axis → ℝ) → ℝ)
    (current : (Axis → ℝ) → Axis → ℝ)
    (currentJacobian : (Axis → ℝ) →
      ((Axis → ℝ) →L[ℝ] (Axis → ℝ)))
    (displacementTimeJacobian : (Axis → ℝ) → Axis → Axis → ℝ)
    (magneticSecond : (Axis → ℝ) → Axis → Axis → Axis → ℝ)
    (exceptionSet : Set (Axis → ℝ))
    (exceptionsCountable : exceptionSet.Countable)
    (currentContinuous : ContinuousOn current (Icc lower upper))
    (currentDerivative : ∀ x ∈
      (Set.pi univ fun j => Ioo (lower j) (upper j)) \ exceptionSet,
      HasFDerivAt current (currentJacobian x) x)
    (chargeRateIntegrable : IntegrableOn chargeRate (Icc lower upper))
    (currentDivergenceIntegrable : IntegrableOn
      (fun x => ∑ i, currentJacobian x (Pi.single i 1) i)
      (Icc lower upper))
    (mixed : ∀ x ∈ Icc lower upper, ∀ component i j,
      magneticSecond x component i j = magneticSecond x component j i)
    (ampereSpatialDerivative : ∀ x ∈ Icc lower upper,
      ∀ component direction,
        displacementTimeJacobian x component direction +
          currentJacobian x (Pi.single direction 1) component =
            curlSpatialDerivative (magneticSecond x) component direction)
    (gaussTimeDerivative : ∀ x ∈ Icc lower upper,
      chargeRate x = ∑ i, displacementTimeJacobian x i i) :
    (∫ x in Icc lower upper, chargeRate x) +
      ∑ i : Axis,
        ((∫ x in Icc (lower ∘ i.succAbove) (upper ∘ i.succAbove),
            current (i.insertNth (upper i) x) i) -
          ∫ x in Icc (lower ∘ i.succAbove) (upper ∘ i.succAbove),
            current (i.insertNth (lower i) x) i) = 0 := by
  have hLocal : ∀ x ∈ Icc lower upper,
      chargeRate x +
        (∑ i, currentJacobian x (Pi.single i 1) i) = 0 := by
    intro x hx
    exact charge_continuity_of_ampere_and_gauss
      (chargeRate x) (displacementTimeJacobian x)
      (fun i j => currentJacobian x (Pi.single j 1) i)
      (magneticSecond x) (mixed x hx)
      (ampereSpatialDerivative x hx) (gaussTimeDerivative x hx)
  have hBox := box_balance_of_local_conservation lower upper bounds
    chargeRate (fun _ => 0) current currentJacobian exceptionSet
    exceptionsCountable currentContinuous currentDerivative
    chargeRateIntegrable currentDivergenceIntegrable hLocal
  simpa using hBox

#print axioms divergence_curl_zero
#print axioms charge_continuity_of_ampere_and_gauss
#print axioms charge_box_balance_of_ampere_and_gauss

end GeoLean.Physics.MaxwellContinuumCharge

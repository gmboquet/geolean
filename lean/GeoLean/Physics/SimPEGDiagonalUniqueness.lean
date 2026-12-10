import GeoLean.Physics.DiagonalMassPositivity
import GeoLean.Physics.SimPEGMaxwellEnergy

/-!
# SimPEG reduced-system uniqueness with positive diagonal mass operators

Source anchor: OA-GEO-W2529422904, Heagy et al., *A framework for simulation
and inversion in electromagnetics*, submitted PDF SHA-256
`62d418b31504714fec889a7224101cabe7a26ad83457ba31d895bcb73057f242`,
physical p. 13, Eq. (13).

This module specializes `SimPEGMaxwellEnergy.reduced_electric_unique` to real
diagonal edge and face mass operators on finite complex Euclidean spaces.
Positive-definiteness and reality of the diagonal self-pairings are proved by
`DiagonalMassPositivity`.  The curl adjoint law, nonzero purely imaginary
frequency, common sources, and the two reduced equations remain explicit
hypotheses.  This is a uniqueness theorem only; it does not prove existence,
construct a SimPEG mesh, or bind the diagonal weights to a physical material
calibration.
-/

namespace GeoLean.Physics.SimPEGDiagonalUniqueness

open scoped InnerProductSpace
open GeoLean.Physics.DiagonalMassPositivity
open GeoLean.Physics.SimPEGMaxwellElimination

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Two solutions of the same inhomogeneous reduced discrete Eq. (13) are
equal when the edge and face mass operators are real diagonal operators with
strictly positive weights.  All remaining operator, frequency, source, and
solution premises are explicit. -/
theorem reduced_electric_unique_diagonal
    (curl : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ κ)
    (adjointCurl : EuclideanSpace ℂ κ →ₗ[ℂ] EuclideanSpace ℂ ι)
    (edgeWeight : ι → ℝ) (faceWeight : κ → ℝ)
    (positiveEdgeWeight : ∀ i, 0 < edgeWeight i)
    (positiveFaceWeight : ∀ j, 0 < faceWeight j)
    (frequencyFactor : ℂ)
    (magneticSource : EuclideanSpace ℂ κ)
    (electricSource : EuclideanSpace ℂ ι)
    (electric₁ electric₂ : EuclideanSpace ℂ ι)
    (adjoint : ∀ (e : EuclideanSpace ℂ ι) (f : EuclideanSpace ℂ κ),
      ⟪adjointCurl f, e⟫_ℂ = ⟪f, curl e⟫_ℂ)
    (purelyImaginaryFrequency : frequencyFactor.re = 0)
    (nonzeroFrequency : frequencyFactor ≠ 0)
    (reduced₁ : Reduced curl (diagonalMass faceWeight) adjointCurl
      (diagonalMass edgeWeight) frequencyFactor electric₁
      magneticSource electricSource)
    (reduced₂ : Reduced curl (diagonalMass faceWeight) adjointCurl
      (diagonalMass edgeWeight) frequencyFactor electric₂
      magneticSource electricSource) :
    electric₁ = electric₂ := by
  exact SimPEGMaxwellEnergy.reduced_electric_unique
    curl (diagonalMass faceWeight) adjointCurl (diagonalMass edgeWeight)
    frequencyFactor magneticSource electricSource electric₁ electric₂
    adjoint
    (selfPairing_diagonalMass_re_pos faceWeight positiveFaceWeight)
    (selfPairing_diagonalMass_im edgeWeight)
    (selfPairing_diagonalMass_re_pos edgeWeight positiveEdgeWeight)
    purelyImaginaryFrequency nonzeroFrequency reduced₁ reduced₂

#print axioms reduced_electric_unique_diagonal

end GeoLean.Physics.SimPEGDiagonalUniqueness

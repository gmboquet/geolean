import Mathlib

/-!
# SimPEG geophysical electromagnetics: the frequency-domain E–B reduction

Heagy et al., *A framework for simulation and inversion in electromagnetics*,
Computers & Geosciences (2017), DOI 10.1016/j.cageo.2017.06.018,
physical PDF p. 12 Eq. (11) and p. 13 Eq. (13).

`E` and `F` are edge-field and face-flux vector spaces. `curl` maps edges to
faces; `faceMass` represents the face inner product with inverse magnetic
permeability; `adjointCurl` maps faces back to edges; `edgeMass` represents
the edge inner product with conductivity. `frequencyFactor` is the paper's
`iω`. The first theorem proves the paper's elimination exactly for arbitrary
finite or infinite dimensional complex vector spaces and linear operators.
It does not assume a particular mesh, material, source, or boundary condition.

The source-specific geometric discretization of Maxwell's equations, the
constitutive mass matrices, numerical solver, inverse problem, synthetic and
field experiments, and observed errors are separate unproved obligations.
-/

namespace GeoLean.Physics.SimPEGMaxwellElimination

variable {E F : Type*} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup F] [Module ℂ F]

def FirstOrder (curl : E →ₗ[ℂ] F) (faceMass : F →ₗ[ℂ] F)
    (adjointCurl : F →ₗ[ℂ] E) (edgeMass : E →ₗ[ℂ] E)
    (frequencyFactor : ℂ) (electric : E) (magnetic : F)
    (magneticSource : F) (electricSource : E) : Prop :=
  curl electric + frequencyFactor • magnetic = magneticSource ∧
    adjointCurl (faceMass magnetic) - edgeMass electric = electricSource

def Reduced (curl : E →ₗ[ℂ] F) (faceMass : F →ₗ[ℂ] F)
    (adjointCurl : F →ₗ[ℂ] E) (edgeMass : E →ₗ[ℂ] E)
    (frequencyFactor : ℂ) (electric : E)
    (magneticSource : F) (electricSource : E) : Prop :=
  adjointCurl (faceMass (curl electric)) +
      frequencyFactor • edgeMass electric =
    adjointCurl (faceMass magneticSource) -
      frequencyFactor • electricSource

/-- Equation (13) follows algebraically from both rows of Eq. (11).
No division by frequency is used, so this implication also holds at zero. -/
theorem eq11_implies_eq13
    (curl : E →ₗ[ℂ] F) (faceMass : F →ₗ[ℂ] F)
    (adjointCurl : F →ₗ[ℂ] E) (edgeMass : E →ₗ[ℂ] E)
    (frequencyFactor : ℂ) (electric : E) (magnetic : F)
    (magneticSource : F) (electricSource : E)
    (firstOrder : FirstOrder curl faceMass adjointCurl edgeMass
      frequencyFactor electric magnetic magneticSource electricSource) :
    Reduced curl faceMass adjointCurl edgeMass frequencyFactor electric
      magneticSource electricSource := by
  rcases firstOrder with ⟨faraday, ampere⟩
  have mapped := congrArg (fun flux : F => adjointCurl (faceMass flux)) faraday
  simp only [map_add, map_smul] at mapped
  have ampere' : adjointCurl (faceMass magnetic) =
      edgeMass electric + electricSource := by
    calc
      _ = electricSource + edgeMass electric := sub_eq_iff_eq_add.mp ampere
      _ = _ := add_comm _ _
  rw [ampere', smul_add] at mapped
  dsimp [Reduced]
  apply eq_sub_iff_add_eq.mpr
  calc
    adjointCurl (faceMass (curl electric)) +
        frequencyFactor • edgeMass electric + frequencyFactor • electricSource =
      adjointCurl (faceMass (curl electric)) +
        (frequencyFactor • edgeMass electric +
         frequencyFactor • electricSource) := by abel
    _ = adjointCurl (faceMass magneticSource) := mapped

/-- At nonzero frequency the reduced electric solution uniquely reconstructs
the magnetic flux required by Eq. (11). This is a statement about the two
algebraic formulations, not uniqueness of the electric solution itself. -/
theorem eq13_reconstructs_eq11
    (curl : E →ₗ[ℂ] F) (faceMass : F →ₗ[ℂ] F)
    (adjointCurl : F →ₗ[ℂ] E) (edgeMass : E →ₗ[ℂ] E)
    (frequencyFactor : ℂ) (electric : E)
    (magneticSource : F) (electricSource : E)
    (nonzeroFrequency : frequencyFactor ≠ 0)
    (reduced : Reduced curl faceMass adjointCurl edgeMass frequencyFactor
      electric magneticSource electricSource) :
    FirstOrder curl faceMass adjointCurl edgeMass frequencyFactor
      electric (frequencyFactor⁻¹ • (magneticSource - curl electric))
      magneticSource electricSource := by
  constructor
  · dsimp [FirstOrder]
    rw [smul_smul]
    simp [nonzeroFrequency]
  · dsimp [FirstOrder]
    have mapped :
        adjointCurl (faceMass
          (frequencyFactor⁻¹ • (magneticSource - curl electric))) =
          frequencyFactor⁻¹ •
            (adjointCurl (faceMass magneticSource) -
             adjointCurl (faceMass (curl electric))) := by
      simp only [map_smul, map_sub]
    rw [mapped]
    have reduced' :
        adjointCurl (faceMass magneticSource) -
          adjointCurl (faceMass (curl electric)) =
        frequencyFactor • (edgeMass electric + electricSource) := by
      dsimp [Reduced] at reduced
      rw [smul_add]
      apply sub_eq_iff_eq_add.mpr
      calc
        adjointCurl (faceMass magneticSource) =
            (adjointCurl (faceMass (curl electric)) +
              frequencyFactor • edgeMass electric) +
              frequencyFactor • electricSource := by
                rw [reduced]
                abel
        _ = _ := by abel
    rw [reduced', smul_smul]
    simp [nonzeroFrequency]

#print axioms eq11_implies_eq13
#print axioms eq13_reconstructs_eq11

end GeoLean.Physics.SimPEGMaxwellElimination

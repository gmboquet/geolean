import GeoLean.Physics.SimPEGMaxwellElimination

/-!
# SimPEG geophysical electromagnetics: source-free reduced uniqueness

Source anchors for OA-GEO-W2529422904 (external receipt
`references/OA-GEO-W2529422904/simpeg_maxwell_elimination_formal_subclaim.json`,
receipt SHA-256 `54656ac99885518040f50bdfa6b80b63caf8eaaab181117f90b7081845341d3e`):

* Heagy et al., *A framework for simulation and inversion in electromagnetics*,
  submitted PDF SHA-256
  `62d418b31504714fec889a7224101cabe7a26ad83457ba31d895bcb73057f242`,
  physical p. 6, Eqs. (2)–(3): frequency-domain quasi-static equations and the
  conductivity/permeability constitutive laws; the text states symmetric
  positive-definite anisotropic material tensors.
* Physical p. 12, Eq. (11): the discrete E–B system.
* Physical p. 13, Eq. (13): the reduced operator
  `Cᵀ Mμ⁻¹ C + iω Mσ`. The same page describes the natural boundary conditions
  used to construct the differential operators.

The theorem below is a conditional theorem about that discrete reduced
operator. It takes the complex-inner-product adjoint law, positive-definite
diagonal real parts, and a real conductive diagonal as explicit premises. In
particular, the paper's printed transpose and its material/boundary discussion
do not by themselves prove those premises for the abstract operators used here.

This is not a derivation of continuum Maxwell equations, a proof that a mesh
or constitutive mass matrix has the required properties, an existence theorem,
or a numerical convergence result.
-/

namespace GeoLean.Physics.SimPEGMaxwellEnergy

open scoped InnerProductSpace
open GeoLean.Physics.SimPEGMaxwellElimination

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Pairing a source-free reduced discrete Eq. (13) solution with itself makes
its real face energy vanish. Only the adjoint law, reality of the conductive
edge pairing, and a purely imaginary frequency factor are needed. -/
theorem sourceFree_reduced_faceEnergy_re_eq_zero
    (curl : E →ₗ[ℂ] F) (faceMass : F →ₗ[ℂ] F)
    (adjointCurl : F →ₗ[ℂ] E) (edgeMass : E →ₗ[ℂ] E)
    (frequencyFactor : ℂ) (electric : E)
    (adjoint : ∀ (e : E) (f : F),
      ⟪adjointCurl f, e⟫_ℂ = ⟪f, curl e⟫_ℂ)
    (edgeDiagonalReal : ∀ e : E, (⟪edgeMass e, e⟫_ℂ).im = 0)
    (purelyImaginaryFrequency : frequencyFactor.re = 0)
    (sourceFree : Reduced curl faceMass adjointCurl edgeMass frequencyFactor
      electric 0 0) :
    (⟪faceMass (curl electric), curl electric⟫_ℂ).re = 0 := by
  have reducedZero :
      adjointCurl (faceMass (curl electric)) +
        frequencyFactor • edgeMass electric = 0 := by
    simpa [Reduced] using sourceFree
  have paired := congrArg (fun e : E => ⟪e, electric⟫_ℂ) reducedZero
  dsimp only at paired
  rw [inner_add_left, adjoint, inner_smul_left, inner_zero_left] at paired
  have realPaired := congrArg Complex.re paired
  simp only [Complex.add_re, Complex.mul_re, Complex.zero_re,
    Complex.conj_re, Complex.conj_im, edgeDiagonalReal,
    purelyImaginaryFrequency] at realPaired
  linarith

/-- A source-free solution of the reduced discrete Eq. (13) vanishes when the
curl pairing is adjoint, both material diagonals have positive-definite real
parts, the conductive diagonal is real, and the frequency factor is nonzero and
purely imaginary.

Taking the inner product with `electric` makes the imaginary conductive term
real-free; the remaining real face energy forces `curl electric = 0`. The
reduced equation then gives `frequencyFactor • edgeMass electric = 0`, and the
frequency and conductive-material premises force `electric = 0`. -/
theorem sourceFree_reduced_electric_eq_zero
    (curl : E →ₗ[ℂ] F) (faceMass : F →ₗ[ℂ] F)
    (adjointCurl : F →ₗ[ℂ] E) (edgeMass : E →ₗ[ℂ] E)
    (frequencyFactor : ℂ) (electric : E)
    (adjoint : ∀ (e : E) (f : F),
      ⟪adjointCurl f, e⟫_ℂ = ⟪f, curl e⟫_ℂ)
    (facePositive : ∀ f : F, f ≠ 0 → 0 < (⟪faceMass f, f⟫_ℂ).re)
    (edgeDiagonalReal : ∀ e : E, (⟪edgeMass e, e⟫_ℂ).im = 0)
    (edgePositive : ∀ e : E, e ≠ 0 → 0 < (⟪edgeMass e, e⟫_ℂ).re)
    (purelyImaginaryFrequency : frequencyFactor.re = 0)
    (nonzeroFrequency : frequencyFactor ≠ 0)
    (sourceFree : Reduced curl faceMass adjointCurl edgeMass frequencyFactor
      electric 0 0) :
    electric = 0 := by
  have reducedZero :
      adjointCurl (faceMass (curl electric)) +
        frequencyFactor • edgeMass electric = 0 := by
    simpa [Reduced] using sourceFree
  have faceEnergyZero := sourceFree_reduced_faceEnergy_re_eq_zero
    curl faceMass adjointCurl edgeMass frequencyFactor electric
    adjoint edgeDiagonalReal purelyImaginaryFrequency sourceFree
  have curlZero : curl electric = 0 := by
    by_contra nonzeroCurl
    have positive := facePositive (curl electric) nonzeroCurl
    linarith
  have frequencyEdgeZero : frequencyFactor • edgeMass electric = 0 := by
    simpa [curlZero] using reducedZero
  have edgeZero : edgeMass electric = 0 := by
    rcases smul_eq_zero.mp frequencyEdgeZero with frequencyZero | edgeZero
    · exact (nonzeroFrequency frequencyZero).elim
    · exact edgeZero
  by_contra nonzeroElectric
  have positive := edgePositive electric nonzeroElectric
  rw [edgeZero] at positive
  simp at positive

/-- Any two solutions of the same inhomogeneous reduced discrete Eq. (13) are
equal under the explicit adjoint, material, and frequency premises. Their
difference satisfies the source-free equation, so the source-free vanishing
theorem applies. This is uniqueness only; existence is not asserted. -/
theorem reduced_electric_unique
    (curl : E →ₗ[ℂ] F) (faceMass : F →ₗ[ℂ] F)
    (adjointCurl : F →ₗ[ℂ] E) (edgeMass : E →ₗ[ℂ] E)
    (frequencyFactor : ℂ) (magneticSource : F) (electricSource : E)
    (electric₁ electric₂ : E)
    (adjoint : ∀ (e : E) (f : F),
      ⟪adjointCurl f, e⟫_ℂ = ⟪f, curl e⟫_ℂ)
    (facePositive : ∀ f : F, f ≠ 0 → 0 < (⟪faceMass f, f⟫_ℂ).re)
    (edgeDiagonalReal : ∀ e : E, (⟪edgeMass e, e⟫_ℂ).im = 0)
    (edgePositive : ∀ e : E, e ≠ 0 → 0 < (⟪edgeMass e, e⟫_ℂ).re)
    (purelyImaginaryFrequency : frequencyFactor.re = 0)
    (nonzeroFrequency : frequencyFactor ≠ 0)
    (reduced₁ : Reduced curl faceMass adjointCurl edgeMass frequencyFactor
      electric₁ magneticSource electricSource)
    (reduced₂ : Reduced curl faceMass adjointCurl edgeMass frequencyFactor
      electric₂ magneticSource electricSource) :
    electric₁ = electric₂ := by
  apply sub_eq_zero.mp
  apply sourceFree_reduced_electric_eq_zero
    curl faceMass adjointCurl edgeMass frequencyFactor
    (electric₁ - electric₂) adjoint facePositive edgeDiagonalReal edgePositive
    purelyImaginaryFrequency nonzeroFrequency
  simp only [Reduced, map_sub, smul_sub, map_zero, smul_zero, sub_zero]
  convert sub_eq_zero.mpr (reduced₁.trans reduced₂.symm) using 1
  all_goals abel

#print axioms sourceFree_reduced_faceEnergy_re_eq_zero
#print axioms sourceFree_reduced_electric_eq_zero
#print axioms reduced_electric_unique

end GeoLean.Physics.SimPEGMaxwellEnergy

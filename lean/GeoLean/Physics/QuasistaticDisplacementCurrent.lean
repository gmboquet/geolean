import GeoLean.Physics.SimPEGMaxwellElimination

/-!
# Displacement current omitted by the quasistatic E–B system

Use the exp(iωt) convention. In a linear, nondispersive medium the
displacement-current phasor is iω times the electric displacement. The
operator statements use the same edge space, signs and applied sources as
SimPEGMaxwellElimination. Constitutive mass operators and the accuracy of
their spatial discretization must be supplied by the application.
-/

namespace GeoLean.Physics.QuasistaticDisplacementCurrent

open GeoLean.Physics.SimPEGMaxwellElimination

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [AddCommGroup F] [Module ℂ F]

/-- For scalar, homogeneous conductivity and permittivity with the same
geometric weighting, the displacement current is at most a fraction of
the conductive current whenever |ω| ε ≤ fraction σ. This form also makes
sense at zero frequency or zero electric field. -/
theorem current_bound (omega permittivity conductivity fraction : ℝ) (field : E)
    (hε : 0 ≤ permittivity) (hσ : 0 ≤ conductivity)
    (regime : |omega| * permittivity ≤ fraction * conductivity) :
    ‖(Complex.I * (omega : ℂ)) • ((permittivity : ℂ) • field)‖ ≤
      fraction * ‖(conductivity : ℂ) • field‖ := by
  simp only [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hε, abs_of_nonneg hσ]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right regime (norm_nonneg field)

/-- The left side minus the right side of the quasistatic reduced equation,
evaluated on an electric field from the displacement-inclusive system. -/
noncomputable def reducedResidual (curl : E →ₗ[ℂ] F) (faceMass : F →ₗ[ℂ] F)
    (adjointCurl : F →ₗ[ℂ] E) (edgeMass : E →ₗ[ℂ] E) (z : ℂ)
    (electric : E) (magneticSource : F) (electricSource : E) : E :=
  (adjointCurl (faceMass (curl electric)) + z • edgeMass electric) -
    (adjointCurl (faceMass magneticSource) - z • electricSource)

/-- Including displacement in Ampère's equation produces a signed residual
in the existing quasistatic elimination. The identity holds at zero frequency. -/
theorem reduced_residual_eq (curl : E →ₗ[ℂ] F) (faceMass : F →ₗ[ℂ] F)
    (adjointCurl : F →ₗ[ℂ] E) (edgeMass permittivityMass : E →ₗ[ℂ] E)
    (z : ℂ) (electric : E) (magnetic magneticSource : F) (electricSource : E)
    (faraday : curl electric + z • magnetic = magneticSource)
    (ampere : adjointCurl (faceMass magnetic) - edgeMass electric =
      electricSource + z • permittivityMass electric) :
    reducedResidual curl faceMass adjointCurl edgeMass z electric magneticSource electricSource =
      -(z • (z • permittivityMass electric)) := by
  have reduced := eq11_implies_eq13 curl faceMass adjointCurl edgeMass z
    electric magnetic magneticSource (electricSource + z • permittivityMass electric)
    ⟨faraday, ampere⟩
  unfold Reduced at reduced
  rw [reducedResidual, reduced, smul_add]
  abel

/-- An independently justified bound on the omitted current gives a bound
on the reduced-equation residual at that same field. -/
theorem reduced_residual_bound (curl : E →ₗ[ℂ] F) (faceMass : F →ₗ[ℂ] F)
    (adjointCurl : F →ₗ[ℂ] E) (edgeMass permittivityMass : E →ₗ[ℂ] E)
    (z : ℂ) (electric : E) (magnetic magneticSource : F) (electricSource : E)
    (currentBound : ℝ) (hcurrent : ‖z • permittivityMass electric‖ ≤ currentBound)
    (faraday : curl electric + z • magnetic = magneticSource)
    (ampere : adjointCurl (faceMass magnetic) - edgeMass electric =
      electricSource + z • permittivityMass electric) :
    ‖reducedResidual curl faceMass adjointCurl edgeMass z electric magneticSource electricSource‖ ≤
      ‖z‖ * currentBound := by
  rw [reduced_residual_eq curl faceMass adjointCurl edgeMass permittivityMass z electric
    magnetic magneticSource electricSource faraday ampere, norm_neg, norm_smul]
  exact mul_le_mul_of_nonneg_left hcurrent (norm_nonneg z)

#print axioms current_bound
#print axioms reduced_residual_eq
#print axioms reduced_residual_bound

end GeoLean.Physics.QuasistaticDisplacementCurrent

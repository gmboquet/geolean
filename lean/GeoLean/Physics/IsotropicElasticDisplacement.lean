import Mathlib.Tactic

/-!
# Three-dimensional isotropic small-strain elasticity

At one space-time point, `second u i j` is the derivative in coordinate `j`
of the derivative in coordinate `i` of displacement component `u`.
The material is locally homogeneous and isotropic with spatially constant
Lamé coefficients `lambda` and `mu`; small-strain Hooke stress is assumed.
Commutation of mixed spatial derivatives is an explicit regularity premise.
The algebraic stress-divergence identity below is reusable in seismic,
geodynamic and solid-Earth models. It does not establish a constitutive law
for any paper, material interface, attenuation or numerical scheme.

For an SI interpretation: displacement is m, the Lamé coefficients are Pa,
density is kg/m³, acceleration is m/s², and body-force density is N/m³.
-/

namespace GeoLean.Physics.IsotropicElasticDisplacement

open Finset

abbrev Axis := Fin 3

/-- Spatial gradient of displacement divergence, expressed through the
second spatial derivatives of a vector displacement field. -/
def gradientDivergence (second : Axis → Axis → Axis → ℝ)
    (component : Axis) : ℝ :=
  ∑ k, second k k component

/-- Componentwise Laplacian of the displacement. -/
def laplacian (second : Axis → Axis → Axis → ℝ)
    (component : Axis) : ℝ :=
  ∑ j, second component j j

/-- Divergence of the derivative of the isotropic Hooke stress tensor.
The first term differentiates `lambda * div u * δᵢⱼ`; the second differentiates
`mu * (∂ᵢuⱼ + ∂ⱼuᵢ)`. Spatially varying coefficients require product-rule
terms and therefore are outside this definition. -/
def isotropicStressDivergence (lambda mu : ℝ)
    (second : Axis → Axis → Axis → ℝ) (component : Axis) : ℝ :=
  ∑ j, (lambda * (if component = j then ∑ k, second k k j else 0) +
    mu * (second j component j + second component j j))

/-- Under mixed-derivative symmetry, homogeneous isotropic Hooke stress has
divergence `(lambda + mu) * grad(div u) + mu * Laplacian(u)` in 3-D. -/
theorem isotropic_stress_divergence_identity
    (lambda mu : ℝ) (second : Axis → Axis → Axis → ℝ)
    (mixed : ∀ u i j, second u i j = second u j i)
    (component : Axis) :
    isotropicStressDivergence lambda mu second component =
      (lambda + mu) * gradientDivergence second component +
        mu * laplacian second component := by
  classical
  simp only [isotropicStressDivergence, gradientDivergence, laplacian]
  simp_rw [mul_add, sum_add_distrib]
  have hDiagonal :
      (∑ j : Axis, lambda * (if component = j then
        ∑ k, second k k j else 0)) =
      lambda * (∑ k, second k k component) := by
    simp
  have hMixed : (∑ j : Axis, second j component j) =
      ∑ j, second j j component := by
    apply sum_congr rfl
    intro j _
    exact mixed j component j
  rw [hDiagonal]
  simp_rw [← mul_sum]
  rw [hMixed]
  ring

/-- Local linear momentum plus the constant-coefficient isotropic Hooke
closure yields the three-dimensional displacement wave equation. The
acceleration and body force are independently supplied physical fields. -/
theorem displacement_wave_equation_of_momentum
    (density lambda mu : ℝ)
    (second : Axis → Axis → Axis → ℝ)
    (acceleration bodyForce : Axis → ℝ)
    (mixed : ∀ u i j, second u i j = second u j i)
    (momentum : ∀ i, density * acceleration i =
      isotropicStressDivergence lambda mu second i + bodyForce i)
    (component : Axis) :
    density * acceleration component =
      (lambda + mu) * gradientDivergence second component +
        mu * laplacian second component + bodyForce component := by
  rw [momentum component,
    isotropic_stress_divergence_identity lambda mu second mixed component]

#print axioms isotropic_stress_divergence_identity
#print axioms displacement_wave_equation_of_momentum

end GeoLean.Physics.IsotropicElasticDisplacement

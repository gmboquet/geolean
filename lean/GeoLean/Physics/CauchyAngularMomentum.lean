import GeoLean.Physics.IsotropicElasticDisplacement
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Local angular momentum and Cauchy stress

In an inertial Cartesian frame, `stress i k` is the component in direction
`i` of traction on a plane with outward unit normal in direction `k`.
At a material point the rate of orbital angular momentum per current
volume is the moment of the inertial force density. An ordinary Cauchy
continuum has no independent spin, body couple or couple traction.
Under these assumptions the moment flux is the lever arm times the
traction. Its derivative includes the derivative of the lever arm itself.

The calculation is local to a smooth region and uses a fixed instant.
Discontinuous interfaces require their own traction and balance laws.
-/

namespace GeoLean.Physics.CauchyAngularMomentum

open Finset
open scoped Topology
open GeoLean.Physics.IsotropicElasticDisplacement

noncomputable section

abbrev Point := Axis → ℝ
abbrev Stress := Axis → Axis → Point → ℝ

/-- Cartesian line through `x` in coordinate direction `k`, with signed
distance `s` measured from `x`. -/
def coordinateLine (x : Point) (k : Axis) (s : ℝ) : Point :=
  fun i => if i = k then x i + s else x i

@[simp] theorem coordinateLine_zero (x : Point) (k : Axis) :
    coordinateLine x k 0 = x := by
  funext i
  simp [coordinateLine]

private theorem coordinate_derivative (x : Point) (i k : Axis) :
    HasDerivAt (fun s => coordinateLine x k s i)
      (if i = k then 1 else 0) 0 := by
  by_cases h : i = k
  · simpa [coordinateLine, h] using (hasDerivAt_id (0 : ℝ)).const_add (x i)
  · simpa [coordinateLine, h] using (hasDerivAt_const (0 : ℝ) (x i))

/-- Divergence of a flux row, evaluated using real coordinate derivatives. -/
def divergence (flux : Axis → Point → ℝ) (x : Point) : ℝ :=
  ∑ k, deriv (fun s => flux k (coordinateLine x k s)) 0

def RegularStressAt (stress : Stress) (x : Point) : Prop :=
  ∀ i k, DifferentiableAt ℝ (fun s => stress i k (coordinateLine x k s)) 0

def momentFlux (stress : Stress) (i j k : Axis) (y : Point) : ℝ :=
  y i * stress j k y - y j * stress i k y

/-- The product rule for the moment of contact traction contributes the
antisymmetric pair of stress components. -/
theorem moment_flux_divergence (stress : Stress) (x : Point)
    (regular : RegularStressAt stress x) (i j : Axis) :
    divergence (momentFlux stress i j) x =
      stress j i x - stress i j x +
        (x i * divergence (stress j) x - x j * divergence (stress i) x) := by
  have entry (p q k : Axis) :
      HasDerivAt (fun s => coordinateLine x k s p * stress q k (coordinateLine x k s))
        ((if p = k then 1 else 0) * stress q k x +
          x p * deriv (fun s => stress q k (coordinateLine x k s)) 0) 0 := by
    simpa only [coordinateLine_zero] using
      (coordinate_derivative x p k).fun_mul (regular q k).hasDerivAt
  have term (k : Axis) := ((entry i j k).fun_sub (entry j i k)).deriv
  unfold divergence momentFlux
  simp_rw [term]
  simp [sum_sub_distrib, sum_add_distrib, ite_mul, ← mul_sum]
  ring

/-- Material form of the local balance of orbital angular momentum, in
each oriented coordinate plane. The body force is per current volume. -/
def AngularBalance (stress : Stress) (x : Point) (density : ℝ)
    (acceleration bodyForce : Axis → ℝ) : Prop :=
  ∀ i j, x i * (density * acceleration j) - x j * (density * acceleration i) =
    divergence (momentFlux stress i j) x + (x i * bodyForce j - x j * bodyForce i)

/-- After imposing linear momentum, angular momentum is equivalent to
stress symmetry. No elastic or viscous closure enters this result. -/
theorem angular_balance_iff_symmetric (stress : Stress) (x : Point)
    (density : ℝ) (acceleration bodyForce : Axis → ℝ)
    (regular : RegularStressAt stress x)
    (momentum : ∀ i, density * acceleration i = divergence (stress i) x + bodyForce i) :
    AngularBalance stress x density acceleration bodyForce ↔
      ∀ i j, stress i j x = stress j i x := by
  have component (i j : Axis) :
      (x i * (density * acceleration j) - x j * (density * acceleration i) =
        divergence (momentFlux stress i j) x + (x i * bodyForce j - x j * bodyForce i)) ↔
        stress i j x = stress j i x := by
    rw [moment_flux_divergence stress x regular i j, momentum i, momentum j]
    constructor <;> intro h <;> linear_combination h
  exact ⟨fun h i j => (component i j).1 (h i j), fun h i j => (component i j).2 (h i j)⟩

/-- The material derivative of the specific orbital moment along a
particle trajectory. The two velocity products cancel, leaving the
moment of the material acceleration. -/
theorem orbital_moment_derivative (position velocity : ℝ → Point) (t : ℝ)
    (acceleration : Axis → ℝ)
    (positionRate : ∀ i, HasDerivAt (fun s => position s i) (velocity t i) t)
    (velocityRate : ∀ i, HasDerivAt (fun s => velocity s i) (acceleration i) t)
    (i j : Axis) :
    HasDerivAt (fun s => position s i * velocity s j - position s j * velocity s i)
      (position t i * acceleration j - position t j * acceleration i) t := by
  apply (((positionRate i).fun_mul (velocityRate j)).fun_sub
    ((positionRate j).fun_mul (velocityRate i))).congr_deriv
  ring

/-- Starting directly with the material derivative of orbital moment
per unit mass, the couple-free local torque balance characterizes
stress symmetry at the particle's current position. -/
theorem trajectory_angular_balance_iff_symmetric (stress : Stress)
    (position velocity : ℝ → Point) (t density : ℝ) (acceleration bodyForce : Axis → ℝ)
    (positionRate : ∀ i, HasDerivAt (fun s => position s i) (velocity t i) t)
    (velocityRate : ∀ i, HasDerivAt (fun s => velocity s i) (acceleration i) t)
    (regular : RegularStressAt stress (position t))
    (momentum : ∀ i, density * acceleration i =
      divergence (stress i) (position t) + bodyForce i) :
    (∀ i j, density *
      deriv (fun s => position s i * velocity s j - position s j * velocity s i) t =
      divergence (momentFlux stress i j) (position t) +
        (position t i * bodyForce j - position t j * bodyForce i)) ↔
      ∀ i j, stress i j (position t) = stress j i (position t) := by
  have rate (i j : Axis) : density *
      deriv (fun s => position s i * velocity s j - position s j * velocity s i) t =
      position t i * (density * acceleration j) - position t j * (density * acceleration i) := by
    rw [(orbital_moment_derivative position velocity t acceleration positionRate velocityRate i j).deriv]
    ring
  simp only [rate]
  exact angular_balance_iff_symmetric stress (position t) density acceleration bodyForce regular momentum

/-- A displacement on a Cartesian patch with named first derivatives and
second derivatives at the point of interest. The first derivative witnesses
link the gradient field explicitly to the underlying displacement. -/
structure DisplacementAt (x : Point) where
  displacement : Axis → Point → ℝ
  gradient : Axis → Axis → Point → ℝ
  second : Axis → Axis → Axis → ℝ
  displacementDerivative : ∀ᶠ y in 𝓝 x, ∀ u i, HasDerivAt
    (fun s => displacement u (coordinateLine y i s)) (gradient u i y) 0
  gradientDerivative : ∀ u i j, HasDerivAt
    (fun s => gradient u i (coordinateLine x j s)) (second u i j) 0

/-- Homogeneous, isotropic, infinitesimal-strain Hooke closure, in Pa
when the Lamé coefficients are in Pa and the gradient is dimensionless. -/
def hookeStress {x : Point} (u : DisplacementAt x) (lambda mu : ℝ) : Stress :=
  fun i j y => lambda * (if i = j then ∑ k, u.gradient k k y else 0) +
    mu * (u.gradient j i y + u.gradient i j y)

theorem hooke_symmetric {x : Point} (u : DisplacementAt x) (lambda mu : ℝ)
    (i j : Axis) (y : Point) : hookeStress u lambda mu i j y = hookeStress u lambda mu j i y := by
  by_cases h : i = j
  · subst j
    rfl
  · simp [hookeStress, h, Ne.symm h, add_comm]

private theorem hooke_row_derivative {x : Point} (u : DisplacementAt x)
    (lambda mu : ℝ) (i j : Axis) :
    HasDerivAt (fun s => hookeStress u lambda mu i j (coordinateLine x j s))
      (lambda * (if i = j then ∑ k, u.second k k j else 0) +
        mu * (u.second j i j + u.second i j j)) 0 := by
  have diagonal : HasDerivAt
      (fun s => if i = j then ∑ k, u.gradient k k (coordinateLine x j s) else 0)
      (if i = j then ∑ k, u.second k k j else 0) 0 := by
    by_cases h : i = j
    · simp only [h, if_true]
      exact HasDerivAt.fun_sum (fun k _ => u.gradientDerivative k k j)
    · simpa only [if_neg h] using (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  exact (diagonal.const_mul lambda).add
    (((u.gradientDerivative j i j).add (u.gradientDerivative i j j)).const_mul mu)

/-- Evaluating coordinate derivatives of the constitutive stress recovers
the second-derivative tensor expression used by the displacement module. -/
theorem divergence_hooke {x : Point} (u : DisplacementAt x) (lambda mu : ℝ) (i : Axis) :
    divergence (hookeStress u lambda mu i) x = isotropicStressDivergence lambda mu u.second i := by
  exact sum_congr rfl fun j _ => (hooke_row_derivative u lambda mu i j).deriv

/-- For homogeneous small-strain Hooke stress, local linear momentum
gives angular momentum and, under commuting second derivatives, the
existing three-dimensional displacement wave equation. -/
theorem hooke_balance_and_wave_equation {x : Point} (u : DisplacementAt x)
    (density lambda mu : ℝ) (acceleration bodyForce : Axis → ℝ)
    (mixed : ∀ c i j, u.second c i j = u.second c j i)
    (momentum : ∀ i, density * acceleration i =
      divergence (hookeStress u lambda mu i) x + bodyForce i) :
    AngularBalance (hookeStress u lambda mu) x density acceleration bodyForce ∧
      ∀ i, density * acceleration i = (lambda + mu) * gradientDivergence u.second i +
        mu * laplacian u.second i + bodyForce i := by
  constructor
  · apply (angular_balance_iff_symmetric _ x density acceleration bodyForce
      (fun i j => (hooke_row_derivative u lambda mu i j).differentiableAt) momentum).2
    exact fun i j => hooke_symmetric u lambda mu i j x
  · apply displacement_wave_equation_of_momentum density lambda mu u.second acceleration bodyForce mixed
    simpa only [divergence_hooke] using momentum

#print axioms coordinateLine_zero
#print axioms moment_flux_divergence
#print axioms angular_balance_iff_symmetric
#print axioms orbital_moment_derivative
#print axioms trajectory_angular_balance_iff_symmetric
#print axioms hooke_symmetric
#print axioms divergence_hooke
#print axioms hooke_balance_and_wave_equation

end

end GeoLean.Physics.CauchyAngularMomentum

import Mathlib.Tactic

/-!
# OpenSWPC generalized-Zener stress rate: elastic limit of Eq. (5)

Maeda et al. (2017), *OpenSWPC*, original PDF SHA-256
`7acd12e2ae27e6b7193ff4c59f1c6d1417c5673273c2c54f5a9e64380ab29770`,
physical page 3, Eq. (5). The printed diagonal and off-diagonal equations
are encoded separately below. Here `gradient i j = ∂ⱼvᵢ`; `memory i j ell`
is the paper's `rᵢⱼℓ`. The paper uses dimension `N_D = 3` in the described
case. `lambdaR` and `muR` have units Pa, velocity gradients have s⁻¹,
`tauP` and `tauS` are dimensionless, and memory terms have Pa/s.

This module proves only the algebraic zero-relaxation, zero-memory limit.
The full paper adopts nonzero generalized-Zener attenuation and Eq. (6)
memory dynamics. Those equations, the time integral relating velocity to
displacement, material interfaces and the staggered-grid algorithm remain
separate obligations.
-/

namespace GeoLean.Dynamics.OpenSWPCGZBElasticLimit

open Finset

abbrev Axis := Fin 3

def velocityDivergence (gradient : Axis → Axis → ℝ) : ℝ :=
  ∑ k, gradient k k

/-- Exact componentwise form of the paper's Eq. (5), with a finite number of
generalized-Zener memory variables. -/
def paperStressRate {L : ℕ} (lambdaR muR tauP tauS : ℝ)
    (gradient : Axis → Axis → ℝ)
    (memory : Axis → Axis → Fin L → ℝ)
    (i j : Axis) : ℝ :=
  if i = j then
    (((lambdaR + 2 * muR) * (1 + tauP) -
        2 * muR * (1 + tauS)) * velocityDivergence gradient +
      2 * muR * (1 + tauS) * gradient i i +
      ∑ ell, memory i i ell)
  else
    (muR * (1 + tauS) * (gradient i j + gradient j i) +
      ∑ ell, memory i j ell)

/-- The constant-coefficient isotropic Hooke stress-rate law, with the
Kronecker delta in its volumetric term. -/
def elasticStressRate (lambdaR muR : ℝ)
    (gradient : Axis → Axis → ℝ) (i j : Axis) : ℝ :=
  lambdaR * (if i = j then velocityDivergence gradient else 0) +
    muR * (gradient i j + gradient j i)

/-- The exact generalized-Zener contribution beyond the isotropic elastic
stress-rate term. It remains present in the actual attenuating model. -/
def attenuationCorrection {L : ℕ} (lambdaR muR tauP tauS : ℝ)
    (gradient : Axis → Axis → ℝ)
    (memory : Axis → Axis → Fin L → ℝ)
    (i j : Axis) : ℝ :=
  if i = j then
    (((lambdaR + 2 * muR) * tauP - 2 * muR * tauS) *
      velocityDivergence gradient +
      2 * muR * tauS * gradient i i + ∑ ell, memory i i ell)
  else
    (muR * tauS * (gradient i j + gradient j i) +
      ∑ ell, memory i j ell)

/-- Eq. (5) is an elastic stress-rate term plus the exact attenuation and
memory correction, for arbitrary paper parameters and memory state. -/
theorem paper_eq5_elastic_plus_attenuation {L : ℕ}
    (lambdaR muR tauP tauS : ℝ)
    (gradient : Axis → Axis → ℝ)
    (memory : Axis → Axis → Fin L → ℝ)
    (i j : Axis) :
    paperStressRate lambdaR muR tauP tauS gradient memory i j =
      elasticStressRate lambdaR muR gradient i j +
        attenuationCorrection lambdaR muR tauP tauS gradient memory i j := by
  classical
  by_cases same : i = j
  · subst j
    simp [paperStressRate, elasticStressRate, attenuationCorrection]
    ring
  · simp [paperStressRate, elasticStressRate, attenuationCorrection, same]
    ring

/-- Eq. (5) reduces to the isotropic elastic stress-rate law only when both
relaxation ratios and every memory source are set to zero. This does not
assert that those conditions hold in the paper's attenuating simulations. -/
theorem paper_eq5_elastic_limit {L : ℕ}
    (lambdaR muR : ℝ) (gradient : Axis → Axis → ℝ)
    (i j : Axis) :
    paperStressRate (L := L) lambdaR muR 0 0 gradient
        (fun _ _ _ => 0) i j =
      elasticStressRate lambdaR muR gradient i j := by
  classical
  by_cases same : i = j
  · subst j
    simp [paperStressRate, elasticStressRate]
    ring
  · simp [paperStressRate, elasticStressRate, same]

#print axioms paper_eq5_elastic_limit
#print axioms paper_eq5_elastic_plus_attenuation

end GeoLean.Dynamics.OpenSWPCGZBElasticLimit

import GeoLean.Dynamics.OpenSWPCGZBElasticLimit
import GeoLean.Dynamics.OpenSWPCMemoryCN
import Mathlib.Tactic

/-!
# OpenSWPC generalized-Zener memory equation and one-step control

Maeda et al. (2017), *OpenSWPC*, original PDF SHA-256
`7acd12e2ae27e6b7193ff4c59f1c6d1417c5673273c2c54f5a9e64380ab29770`,
physical page 3, Eq. (6), and physical page 4, Discretization paragraph.
The printed diagonal and off-diagonal memory drives are instantiated for
each Zener body. `gradient i j = ∂ⱼvᵢ`; `relaxation ell = τℓσ` in seconds;
the memory state is a stress-rate term in Pa/s. The per-step gradient is
held fixed when applying the existing scalar Crank–Nicolson theorem. The
paper's full staggered-grid solver and a truncation bound for changing
velocity gradients remain open.
-/

namespace GeoLean.Dynamics.OpenSWPCGZBMemory

open GeoLean.Dynamics.OpenSWPCGZBElasticLimit

/-- The forcing part subtracted from `-rᵢⱼℓ / τℓσ` in printed Eq. (6).
`L` is the number of generalized-Zener bodies and must be positive in any
source-valid use of this expression. -/
noncomputable def eq6Drive {L : ℕ} (lambdaR muR tauP tauS : ℝ)
    (relaxation : Fin L → ℝ) (gradient : Axis → Axis → ℝ)
    (i j : Axis) (ell : Fin L) : ℝ :=
  if i = j then
    ((((lambdaR + 2 * muR) * tauP - 2 * muR * tauS) *
        velocityDivergence gradient +
      2 * muR * tauS * gradient i i) /
        ((L : ℝ) * relaxation ell))
  else
    (muR * tauS * (gradient i j + gradient j i) /
      ((L : ℝ) * relaxation ell))

/-- One paper-indexed memory-variable update using the scalar CN step. -/
noncomputable def nextMemory {L : ℕ} (duration lambdaR muR tauP tauS : ℝ)
    (relaxation : Fin L → ℝ) (gradient : Axis → Axis → ℝ)
    (before : Axis → Axis → Fin L → ℝ)
    (i j : Axis) (ell : Fin L) : ℝ :=
  OpenSWPCMemoryCN.step duration (relaxation ell)
    (eq6Drive lambdaR muR tauP tauS relaxation gradient i j ell)
    (before i j ell)

/-- Every component of the updated memory state satisfies the midpoint
discretization of the paper's Eq. (6) when the drive is fixed for the step.
Positive relaxation and duration avoid zero denominators. -/
theorem next_memory_satisfies_eq6_midpoint {L : ℕ}
    (duration lambdaR muR tauP tauS : ℝ)
    (relaxation : Fin L → ℝ) (gradient : Axis → Axis → ℝ)
    (before : Axis → Axis → Fin L → ℝ)
    (durationPositive : 0 < duration)
    (relaxationPositive : ∀ ell, 0 < relaxation ell)
    (i j : Axis) (ell : Fin L) :
    (nextMemory duration lambdaR muR tauP tauS relaxation gradient
        before i j ell - before i j ell) / duration =
      -(nextMemory duration lambdaR muR tauP tauS relaxation gradient
          before i j ell + before i j ell) /
        (2 * relaxation ell) -
      eq6Drive lambdaR muR tauP tauS relaxation gradient i j ell := by
  unfold nextMemory
  exact OpenSWPCMemoryCN.step_satisfies_cn_residual
    duration (relaxation ell)
    (eq6Drive lambdaR muR tauP tauS relaxation gradient i j ell)
    (before i j ell) durationPositive (relaxationPositive ell)

/-- With zero excess relaxation ratios and zero initial memory, Eq. (6)'s
fixed-drive CN update keeps every memory variable zero. This is the dynamic
premise needed by the elastic-limit corollary of Eq. (5). -/
theorem zero_attenuation_preserves_zero_memory {L : ℕ}
    (duration lambdaR muR : ℝ)
    (relaxation : Fin L → ℝ) (gradient : Axis → Axis → ℝ)
    (i j : Axis) (ell : Fin L) :
    nextMemory duration lambdaR muR 0 0 relaxation gradient
      (fun _ _ _ => 0) i j ell = 0 := by
  classical
  simp [nextMemory, eq6Drive, OpenSWPCMemoryCN.zero_memory_stays_zero]

#print axioms next_memory_satisfies_eq6_midpoint
#print axioms zero_attenuation_preserves_zero_memory

end GeoLean.Dynamics.OpenSWPCGZBMemory

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# A source-level V&V identity for AI117's acoustic wave equation

The paper's original PDF physical page 8, Eq. (7), states
`u_tt - div(v_p²(x) grad u) = s`. Here `c2` denotes the time-independent
spatial field `v_p²`; x and y are the paper's two spatial coordinates.

`Jet` contains values of the field and its derivatives at one point. The
product-rule expressions below require sufficient field regularity and the
equality of mixed derivatives as scientific premises. This theorem does not
establish PDE existence, boundary energy flux, rock-physics closure, GPU
propagator accuracy, geophone data, or the paper's inverse-model results.
-/

namespace GeoLean.Dynamics.AI117AcousticEnergy

structure Jet where
  c2 : ℝ
  c2x : ℝ
  c2y : ℝ
  ut : ℝ
  utt : ℝ
  ux : ℝ
  uy : ℝ
  uxx : ℝ
  uyy : ℝ
  uxt : ℝ
  uyt : ℝ
  source : ℝ

/-- The variable-speed, two-dimensional wave operator in paper Eq. (7). -/
def divSpeedGradient (w : Jet) : ℝ :=
  w.c2x * w.ux + w.c2 * w.uxx + w.c2y * w.uy + w.c2 * w.uyy

def acousticEquation (w : Jet) : Prop :=
  w.utt - divSpeedGradient w = w.source

/-- Time derivative of `1/2 (u_t² + c² |grad u|²)` for static c². -/
def energyRate (w : Jet) : ℝ :=
  w.ut * w.utt + w.c2 * w.ux * w.uxt + w.c2 * w.uy * w.uyt

/-- Nonnegative local acoustic energy density when squared wave speed is
nonnegative. This physical condition is explicit rather than inferred from
the word "velocity" in the paper. -/
noncomputable def energyDensity (w : Jet) : ℝ :=
  (w.ut ^ 2 + w.c2 * (w.ux ^ 2 + w.uy ^ 2)) / 2

theorem energy_density_nonnegative (w : Jet) (speedSquared : 0 ≤ w.c2) :
    0 ≤ energyDensity w := by
  have kinetic : 0 ≤ w.ut ^ 2 := sq_nonneg _
  have gradient : 0 ≤ w.ux ^ 2 + w.uy ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have elastic : 0 ≤ w.c2 * (w.ux ^ 2 + w.uy ^ 2) :=
    mul_nonneg speedSquared gradient
  unfold energyDensity
  exact div_nonneg (add_nonneg kinetic elastic) (by norm_num)

/-- Divergence of energy flux `-c² u_t grad u`, after product rules. -/
def energyFluxDivergence (w : Jet) : ℝ :=
  -(w.uxt * w.c2 * w.ux + w.ut * w.c2x * w.ux + w.ut * w.c2 * w.uxx) -
   (w.uyt * w.c2 * w.uy + w.ut * w.c2y * w.uy + w.ut * w.c2 * w.uyy)

/-- At each regular point, AI117 Eq. (7) implies the local wave-energy
source balance. This is a simulator invariant, not the full paper theory. -/
theorem local_energy_source_balance (w : Jet) (h : acousticEquation w) :
    energyRate w + energyFluxDivergence w = w.ut * w.source := by
  calc
    energyRate w + energyFluxDivergence w =
        w.ut * (w.utt - divSpeedGradient w) := by
          unfold energyRate energyFluxDivergence divSpeedGradient
          ring
    _ = w.ut * w.source := by rw [h]

#print axioms local_energy_source_balance
#print axioms energy_density_nonnegative

end GeoLean.Dynamics.AI117AcousticEnergy

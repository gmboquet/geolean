import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import GeoLean.Dynamics.LARMIPLinearResponse

/-!
# A response kernel derived from linearized state evolution

For a fixed spatial discretization and fixed linearized dynamical regime,
let `A` advance the state one time step, let `b` inject a unit forcing, and
let `c` read a scalar output. The discrete Duhamel formula below derives the
strictly causal response kernel `c (A^lag b)` from this recurrence rather than
assuming a response operator. It is the algebraic bridge used by response-
function calculations such as LARMIP-2, conditional on the scientific claim
that an ice-sheet model is adequately linearized by fixed `A`, `b`, and `c`.
No LARMIP-2 simulator Jacobian or discretization-error bound is supplied here.
-/

namespace GeoLean.Dynamics.LinearStateSpaceResponse

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Zero-anomaly state driven by an integrated scalar forcing sequence. -/
def state (A : V →ₗ[ℝ] V) (b : V) (forcing : ℕ → ℝ) : ℕ → V
  | 0 => 0
  | t + 1 => A (state A b forcing t) + forcing t • b

/-- State created by a unit forcing pulse after the given positive lag. -/
def impulseState (A : V →ₗ[ℝ] V) (b : V) : ℕ → V
  | 0 => b
  | lag + 1 => A (impulseState A b lag)

/-- A fixed linear state evolution has a derived strictly causal pulse sum. -/
theorem state_eq_impulse_sum (A : V →ₗ[ℝ] V) (b : V)
    (forcing : ℕ → ℝ) (t : ℕ) :
    state A b forcing t =
      ∑ k ∈ Finset.range t,
        forcing k • impulseState A b (t - 1 - k) := by
  induction t with
  | zero => simp [state]
  | succ t ih =>
      calc
        state A b forcing (t + 1) =
            A (state A b forcing t) + forcing t • b := rfl
        _ = A (∑ k ∈ Finset.range t,
              forcing k • impulseState A b (t - 1 - k)) + forcing t • b := by
            rw [ih]
        _ = (∑ k ∈ Finset.range t,
              forcing k • A (impulseState A b (t - 1 - k))) +
              forcing t • b := by simp
        _ = (∑ k ∈ Finset.range t,
              forcing k • impulseState A b (t - k)) + forcing t • b := by
            congr 1
            apply Finset.sum_congr rfl
            intro k hk
            have hkt : k < t := Finset.mem_range.mp hk
            have hlag : t - k = (t - 1 - k) + 1 := by omega
            rw [hlag, impulseState]
        _ = ∑ k ∈ Finset.range (t + 1),
              forcing k • impulseState A b ((t + 1) - 1 - k) := by
            rw [Finset.sum_range_succ]
            simp [impulseState]

/-- A scalar diagnostic, such as grounded-ice sea-level contribution, read
from the state. -/
def output (A : V →ₗ[ℝ] V) (b : V) (c : V →ₗ[ℝ] ℝ)
    (forcing : ℕ → ℝ) (t : ℕ) : ℝ :=
  c (state A b forcing t)

/-- The output response function is determined by the state transition,
forcing injection, and observable, under this fixed linear regime. -/
theorem output_eq_strict_convolution (A : V →ₗ[ℝ] V) (b : V)
    (c : V →ₗ[ℝ] ℝ) (forcing : ℕ → ℝ) (t : ℕ) :
    output A b c forcing t =
      ∑ k ∈ Finset.range t,
        forcing k * c (impulseState A b (t - 1 - k)) := by
  rw [output, state_eq_impulse_sum]
  simp

/-- One-sample integrated basal-melt forcing formed from the paper's
region-specific ocean scaling and melt-sensitivity closures. -/
def sampledPaperForcing (timeStep alpha beta delay : ℝ)
    (globalAnomaly : ℝ → ℝ) (k : ℕ) : ℝ :=
  timeStep * GeoLean.Dynamics.LARMIPLinearResponse.meltFromGlobal
    alpha beta delay globalAnomaly (k : ℝ)

/-- Source Eqs. (1), (2), (3), and (7) follow at sampled times from an
explicit fixed linearized state recurrence. The response values are derived
from `A`, `b`, and `c`; this does not identify those objects for any of the
paper's sixteen ice-sheet simulations. -/
theorem paper_output_from_linearized_state
    (A : V →ₗ[ℝ] V) (b : V) (c : V →ₗ[ℝ] ℝ)
    (timeStep alpha beta delay : ℝ)
    (globalAnomaly : ℝ → ℝ) (t : ℕ) :
    output A b c (sampledPaperForcing timeStep alpha beta delay globalAnomaly) t =
      ∑ k ∈ Finset.range t,
        (timeStep * beta * alpha * globalAnomaly ((k : ℝ) - delay)) *
          c (impulseState A b (t - 1 - k)) := by
  rw [output_eq_strict_convolution]
  apply Finset.sum_congr rfl
  intro k _
  simp only [sampledPaperForcing,
    GeoLean.Dynamics.LARMIPLinearResponse.melt_from_global_eq_product]
  ring

/-- Five independent regional linearized evolutions yield the archived
five-sector projection sum. Each sector retains its own state transition,
forcing injection, sea-level diagnostic, ocean scaling, and delay. -/
theorem five_sector_paper_output_from_linearized_state
    (A : Fin 5 → V →ₗ[ℝ] V) (b : Fin 5 → V)
    (c : Fin 5 → V →ₗ[ℝ] ℝ)
    (timeStep beta : ℝ) (alpha delay : Fin 5 → ℝ)
    (globalAnomaly : ℝ → ℝ) (t : ℕ) :
    (∑ r : Fin 5,
      output (A r) (b r) (c r)
        (sampledPaperForcing timeStep (alpha r) beta (delay r) globalAnomaly) t) =
      ∑ r : Fin 5, ∑ k ∈ Finset.range t,
        (timeStep * beta * alpha r *
          globalAnomaly ((k : ℝ) - delay r)) *
            c r (impulseState (A r) (b r) (t - 1 - k)) := by
  apply Finset.sum_congr rfl
  intro r _
  exact paper_output_from_linearized_state
    (A r) (b r) (c r) timeStep (alpha r) beta (delay r) globalAnomaly t

/-- Under a constant switch-on forcing, the increment in state at time `t`
is the unit impulse state after `t` transition steps, scaled by forcing. -/
theorem constant_switch_on_state_increment (A : V →ₗ[ℝ] V) (b : V)
    (mu : ℝ) (t : ℕ) :
    state A b (fun _ => mu) (t + 1) =
      state A b (fun _ => mu) t + mu • impulseState A b t := by
  induction t with
  | zero => simp [state, impulseState]
  | succ t ih =>
      calc
        state A b (fun _ => mu) (t + 1 + 1) =
            A (state A b (fun _ => mu) (t + 1)) + mu • b := rfl
        _ = A (state A b (fun _ => mu) t +
              mu • impulseState A b t) + mu • b := by rw [ih]
        _ = state A b (fun _ => mu) (t + 1) +
              mu • impulseState A b (t + 1) := by
            rw [map_add, map_smul]
            change A (state A b (fun _ => mu) t) +
              mu • A (impulseState A b t) + mu • b =
                (A (state A b (fun _ => mu) t) + mu • b) +
                  mu • A (impulseState A b t)
            abel

/-- The discrete analogue of the paper's Eq. (4): differentiating the
constant switch-on output gives the response kernel times forcing. -/
theorem constant_switch_on_output_increment (A : V →ₗ[ℝ] V) (b : V)
    (c : V →ₗ[ℝ] ℝ) (mu : ℝ) (t : ℕ) :
    output A b c (fun _ => mu) (t + 1) -
      output A b c (fun _ => mu) t =
        mu * c (impulseState A b t) := by
  rw [output, constant_switch_on_state_increment]
  simp [output, map_add, map_smul, smul_eq_mul]

/-- For nonzero constant forcing, the response kernel is recovered exactly
from the finite difference of two successive switch-on outputs. -/
theorem recover_impulse_from_constant_switch_on (A : V →ₗ[ℝ] V) (b : V)
    (c : V →ₗ[ℝ] ℝ) (mu : ℝ) (hmu : mu ≠ 0) (t : ℕ) :
    c (impulseState A b t) =
      (output A b c (fun _ => mu) (t + 1) -
        output A b c (fun _ => mu) t) / mu := by
  rw [constant_switch_on_output_increment]
  field_simp

/-- In the fixed linear regime, scaling a constant melt forcing scales the
entire state trajectory by exactly the same factor. -/
theorem constant_switch_on_state_scales (A : V →ₗ[ℝ] V) (b : V)
    (mu scale : ℝ) (t : ℕ) :
    state A b (fun _ => scale * mu) t =
      scale • state A b (fun _ => mu) t := by
  induction t with
  | zero => simp [state]
  | succ t ih =>
      change A (state A b (fun _ => scale * mu) t) +
        (scale * mu) • b =
          scale • (A (state A b (fun _ => mu) t) + mu • b)
      rw [ih, map_smul, smul_add, smul_smul]

/-- The same exact scaling holds for the diagnostic sea-level response.
Nonzero fitted exponents in the paper therefore quantify departure from
this fixed-linear-state idealization. -/
theorem constant_switch_on_output_scales (A : V →ₗ[ℝ] V) (b : V)
    (c : V →ₗ[ℝ] ℝ) (mu scale : ℝ) (t : ℕ) :
    output A b c (fun _ => scale * mu) t =
      scale * output A b c (fun _ => mu) t := by
  unfold output
  rw [constant_switch_on_state_scales]
  simp

#print axioms state_eq_impulse_sum
#print axioms output_eq_strict_convolution
#print axioms paper_output_from_linearized_state
#print axioms five_sector_paper_output_from_linearized_state
#print axioms constant_switch_on_state_increment
#print axioms constant_switch_on_output_increment
#print axioms recover_impulse_from_constant_switch_on
#print axioms constant_switch_on_state_scales
#print axioms constant_switch_on_output_scales

end GeoLean.Dynamics.LinearStateSpaceResponse

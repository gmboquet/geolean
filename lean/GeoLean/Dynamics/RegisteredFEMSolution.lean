import GeoLean.Dynamics.RegisteredFEMRequest
import GeoLean.Dynamics.AffineForcedFlow

/-! Instantiate the registered enclosure with the controlled affine solution
starting at the exact initial state and driven by the continuum FEM output. -/
namespace GeoLean.Dynamics.RegisteredFEMSolution

open GeoLean.FEM
open GeoLean.FEM.AnisotropicSource (EnergyDual Packet)
open GeoLean.FEM.MixedSquareProblem (problem source weak_solution_exists)
open ForcedMultirateHistory FEMForcingTransfer RegisteredFEMPublication RegisteredFEMRequest

def ExactSolution (reg : Registration) (p : Packet) (h : History) (result : Result) : Prop :=
  ∃ (functional : EnergyDual) (solution : ℝ → RealPoint),
    p.qoi = some functional ∧
    solution (h.initial.time : ℝ) = h.initial.value.real ∧
    (∀ entry ∈ h.stages, FollowsConstant h.model reg.slowForcing entry.1 solution
      (reg.transferReal (MixedSquareQoI.output functional
        ((problem (source p)).value (weak_solution_exists (source p)))))) ∧
    PublishedTrajectory h result solution

/-- The exact stage equations and initial value have a common real solution.
The model is the checked affine field with the actual registered FEM forcing. -/
theorem exists_exact_solution {reg : Registration} {p : Packet} {h : History} {result : Result}
    {lower upper : ℚ} (fem : QoI p lower upper) (checked : h.checkEnclosure = some result)
    (transfer : TransferConditions reg p h lower upper) : ExactSolution reg p h result := by
  cases selected : p.qoi with
  | none =>
    simp [QoI, MixedSquareQoI.Enclosure, selected] at fem
  | some functional =>
    let q := MixedSquareQoI.output functional ((problem (source p)).value (weak_solution_exists (source p)))
    let exactHistory : History := { h with initial := { h.initial with numerical := 0 } }
    obtain ⟨solution, initialDistance, laws⟩ := AffineForcedFlow.exists_history_solution
      exactHistory reg.slowForcing (reg.transferReal q) (by exact le_refl (0 : ℚ))
    change dist h.initial.value.real (solution (h.initial.time : ℝ)) ≤ ((0 : ℚ) : ℝ) at initialDistance
    have exactInitial : solution (h.initial.time : ℝ) = h.initial.value.real :=
      (dist_eq_zero.mp (le_antisymm (by simpa using initialDistance) dist_nonneg)).symm
    have conditions := (History.enclosure_view checked).1
    obtain ⟨_, _, _, _, _, nonnegative, _⟩ := conditions
    have initial : dist h.initial.value.real (solution (h.initial.time : ℝ)) ≤ (h.initial.numerical : ℝ) := by
      rw [exactInitial, dist_self]
      exact_mod_cast nonnegative
    have enclosed := couple fem (History.checked_enclosure_sound checked) transfer
    unfold CoupledEnclosure at enclosed
    rw [selected] at enclosed
    exact ⟨functional, solution, selected, exactInitial, laws, enclosed solution initial laws⟩

/-- The request and both protocols select the same model, schedule and readout
table as the verified publication enclosing the exact initial-value solution. -/
theorem request_bound_exact_solution {limits bits resultBits pins raw numerical request registration affine
    history publication packet claim r}
    (selected : BoundInputs limits bits pins raw r)
    (publicationChecked : Checks bits resultBits pins.registration pins.affine numerical registration
      affine history publication packet claim r)
    (fem : MixedSquareReplay.Checks bits numerical request packet claim) :
    BoundInputs limits bits pins raw r ∧ ExactSolution r.registration packet r.input.history r.result := by
  have trace := OriginalHistory.replayTrace_checked publicationChecked.trace
  have checked : r.input.history.checkEnclosure = some r.result := by
    simp only [History.checkEnclosure, trace, Option.map_some]
  exact ⟨selected, exists_exact_solution fem.enclosures.continuumOutput checked publicationChecked.transfer⟩

#print axioms exists_exact_solution
#print axioms request_bound_exact_solution

end GeoLean.Dynamics.RegisteredFEMSolution

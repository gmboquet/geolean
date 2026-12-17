import GeoLean.Numerics.OrientedTransverseBalance

/-! Conservation of Cartesian inventory shared between one storage node and
finitely many adjoining portions of a network. The constitutive arm law
supplies the axial and transverse fluxes on a common support. -/
namespace GeoLean.Numerics.CartesianJunctionBalance

open OrientedTransverseBalance (project)
open scoped BigOperators

/-- The signed common measure can include orientation, width and duration.
The arm's axial flux already contains its pressure contribution. -/
noncomputable def armImpulse (tx ty scale axial transverse : ℝ) : ℝ × ℝ :=
  (scale * (axial * tx - transverse * ty), scale * (axial * ty + transverse * tx))

theorem arm_impulse_projects (tx ty scale axial transverse : ℝ)
    (unit : tx ^ 2 + ty ^ 2 = 1) :
    let impulse := armImpulse tx ty scale axial transverse
    project tx ty impulse.1 impulse.2 = scale * axial ∧
      project (-ty) tx impulse.1 impulse.2 = scale * transverse := by
  dsimp only
  constructor
  · calc
      _ = scale * axial * (tx ^ 2 + ty ^ 2) := by unfold armImpulse project; ring
      _ = _ := by rw [unit, mul_one]
  · calc
      _ = scale * transverse * (tx ^ 2 + ty ^ 2) := by unfold armImpulse project; ring
      _ = _ := by rw [unit, mul_one]

/-- Recover the advective and pressure contributions once in the axial
projection. The transverse projection is independent of both. -/
theorem pressure_inclusive_arm_projects (tx ty scale axial transverse advective pressure : ℝ)
    (unit : tx ^ 2 + ty ^ 2 = 1) (decompose : axial = advective + pressure) :
    let impulse := armImpulse tx ty scale axial transverse
    project tx ty impulse.1 impulse.2 = scale * advective + scale * pressure ∧
      project (-ty) tx impulse.1 impulse.2 = scale * transverse := by
  have axes := arm_impulse_projects tx ty scale axial transverse unit
  dsimp only at axes ⊢
  exact ⟨by rw [axes.1, decompose, mul_add], axes.2⟩

theorem project_opposite (axisX axisY east north : ℝ) :
    project axisX axisY (-east) (-north) = -project axisX axisY east north := by
  unfold project
  ring

/-- Add the actual local balances. Each arm is one shared impulse.
Source, outlet, and force are signed extensive contributions. -/
theorem paired_inventory_balance {ι M : Type*} [AddCommGroup M] (arms : Finset ι)
    (reachBefore reachAfter reachExternal impulse : ι → M)
    (nodeBefore nodeAfter nodeExterior nodeOutlet force : M)
    (nodeBalance :
      nodeAfter = nodeBefore + (∑ i ∈ arms, impulse i) + nodeExterior + nodeOutlet + force)
    (reachBalance : ∀ i ∈ arms, reachAfter i = reachBefore i + reachExternal i - impulse i) :
    (∑ i ∈ arms, reachAfter i) + nodeAfter =
      (∑ i ∈ arms, reachBefore i) + nodeBefore +
        (∑ i ∈ arms, reachExternal i) + nodeExterior + nodeOutlet + force := by
  have summed : (∑ i ∈ arms, reachAfter i) =
      ∑ i ∈ arms, (reachBefore i + reachExternal i - impulse i) :=
    Finset.sum_congr rfl reachBalance
  rw [summed, Finset.sum_sub_distrib, Finset.sum_add_distrib, nodeBalance]
  abel

/-- A withdrawal carrying the opening velocity removes the corresponding
fraction of opening momentum. Form the quotient on positive volume. -/
theorem prorata_retained_momentum {volume momentum debit : ℝ}
    (wet : 0 < volume) :
    momentum - debit * (momentum / volume) =
      (volume - debit) * (momentum / volume) := by
  have carry : volume * (momentum / volume) = momentum := by
    rw [mul_comm volume, div_mul_cancel₀ _ wet.ne']
  rw [sub_mul, carry]

theorem gross_debit_before_arrivals {volume debit arrival : ℝ}
    (debitCovered : debit ≤ volume) (arrivalNonnegative : 0 ≤ arrival) :
    0 ≤ volume - debit ∧ 0 ≤ volume - debit + arrival := by
  have retained := sub_nonneg.mpr debitCovered
  exact ⟨retained, add_nonneg retained arrivalNonnegative⟩

#print axioms arm_impulse_projects
#print axioms pressure_inclusive_arm_projects
#print axioms project_opposite
#print axioms paired_inventory_balance
#print axioms prorata_retained_momentum
#print axioms gross_debit_before_arrivals

end GeoLean.Numerics.CartesianJunctionBalance

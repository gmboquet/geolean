import Mathlib.Tactic

/-!
# Conservation on an arbitrary finite oriented mesh

Every internal interface has a source cell and a destination cell. Its transfer
appears once as outflow and once as inflow. The theorem holds for any finite
mesh topology and any signed flux values. Boundary transfers and external
sources remain separate; identifying an actual paper's mesh, field equation,
material law, units, initial state and boundary conditions is a further
source-specific obligation.
-/

namespace GeoLean.Continuum.OrientedMeshConservation

variable {Cell Edge : Type} [Fintype Cell] [Fintype Edge] [DecidableEq Cell]

structure Mesh (Cell Edge : Type) where
  tail : Edge → Cell
  head : Edge → Cell

def outgoing (mesh : Mesh Cell Edge) (flux : Edge → ℚ) (cell : Cell) : ℚ :=
  ∑ edge : Edge, if mesh.tail edge = cell then flux edge else 0

def incoming (mesh : Mesh Cell Edge) (flux : Edge → ℚ) (cell : Cell) : ℚ :=
  ∑ edge : Edge, if mesh.head edge = cell then flux edge else 0

theorem total_outgoing (mesh : Mesh Cell Edge) (flux : Edge → ℚ) :
    (∑ cell : Cell, outgoing mesh flux cell) = ∑ edge : Edge, flux edge := by
  simp only [outgoing]
  rw [Finset.sum_comm]
  simp

theorem total_incoming (mesh : Mesh Cell Edge) (flux : Edge → ℚ) :
    (∑ cell : Cell, incoming mesh flux cell) = ∑ edge : Edge, flux edge := by
  simp only [incoming]
  rw [Finset.sum_comm]
  simp

theorem internal_flux_cancels (mesh : Mesh Cell Edge) (flux : Edge → ℚ) :
    ∑ cell : Cell, (incoming mesh flux cell - outgoing mesh flux cell) = 0 := by
  rw [Finset.sum_sub_distrib, total_incoming, total_outgoing]
  ring

def afterStep (mesh : Mesh Cell Edge) (flux : Edge → ℚ)
    (before source boundaryIn boundaryOut : Cell → ℚ) (duration : ℚ)
    (cell : Cell) : ℚ :=
  before cell + duration *
    (source cell + boundaryIn cell - boundaryOut cell +
      incoming mesh flux cell - outgoing mesh flux cell)

/-! External source and boundary terms have inventory-per-time units. The
duration has time units, so `afterStep` has the same inventory units as
`before`. This mathematical module does not enforce physical dimensions. -/

theorem global_inventory_balance (mesh : Mesh Cell Edge) (flux : Edge → ℚ)
    (before source boundaryIn boundaryOut : Cell → ℚ) (duration : ℚ) :
    (∑ cell : Cell,
      afterStep mesh flux before source boundaryIn boundaryOut duration cell) =
    (∑ cell : Cell, before cell) + duration *
      ((∑ cell : Cell, source cell) +
       (∑ cell : Cell, boundaryIn cell) -
       (∑ cell : Cell, boundaryOut cell)) := by
  simp only [afterStep, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [total_incoming, total_outgoing]
  ring

/-- A paper-specific update may instantiate the local balance without using
`afterStep` as its implementation. The local equation is a required premise. -/
theorem global_inventory_from_local_balance (mesh : Mesh Cell Edge)
    (flux : Edge → ℚ) (before after source boundaryIn boundaryOut : Cell → ℚ)
    (duration : ℚ)
    (localBalance : ∀ cell,
      after cell = afterStep mesh flux before source boundaryIn boundaryOut duration cell) :
    (∑ cell : Cell, after cell) =
      (∑ cell : Cell, before cell) + duration *
        ((∑ cell : Cell, source cell) +
         (∑ cell : Cell, boundaryIn cell) -
         (∑ cell : Cell, boundaryOut cell)) := by
  calc
    _ = ∑ cell : Cell,
        afterStep mesh flux before source boundaryIn boundaryOut duration cell := by
          apply Finset.sum_congr rfl
          intro cell _
          exact localBalance cell
    _ = _ := global_inventory_balance mesh flux before source
      boundaryIn boundaryOut duration

/-- A moving mesh stores volume-weighted fields. This identity allows the
cell volume to change across the step; the user must establish the local
inventory balance and the physical validity of both volume fields. -/
theorem moving_volume_field_balance (mesh : Mesh Cell Edge)
    (flux : Edge → ℚ)
    (volumeBefore volumeAfter fieldBefore fieldAfter source boundaryIn boundaryOut :
      Cell → ℚ) (duration : ℚ)
    (localBalance : ∀ cell,
      volumeAfter cell * fieldAfter cell =
        volumeBefore cell * fieldBefore cell + duration *
          (source cell + boundaryIn cell - boundaryOut cell +
           incoming mesh flux cell - outgoing mesh flux cell)) :
    (∑ cell : Cell, volumeAfter cell * fieldAfter cell) =
      (∑ cell : Cell, volumeBefore cell * fieldBefore cell) + duration *
        ((∑ cell : Cell, source cell) +
         (∑ cell : Cell, boundaryIn cell) -
         (∑ cell : Cell, boundaryOut cell)) := by
  apply global_inventory_from_local_balance mesh flux
    (fun cell => volumeBefore cell * fieldBefore cell)
    (fun cell => volumeAfter cell * fieldAfter cell)
    source boundaryIn boundaryOut duration
  intro cell
  simpa only [afterStep] using localBalance cell

/-- Sum of the actual cell residuals is exactly the global conservation
defect. This makes approximation or solver error visible to V&V. -/
theorem global_residual_identity (mesh : Mesh Cell Edge)
    (flux : Edge → ℚ) (before after source boundaryIn boundaryOut : Cell → ℚ)
    (duration : ℚ) :
    (∑ cell : Cell, after cell) -
      ((∑ cell : Cell, before cell) + duration *
        ((∑ cell : Cell, source cell) +
         (∑ cell : Cell, boundaryIn cell) -
         (∑ cell : Cell, boundaryOut cell))) =
    ∑ cell : Cell,
      (after cell - afterStep mesh flux before source boundaryIn boundaryOut duration cell) := by
  rw [Finset.sum_sub_distrib, global_inventory_balance]

/-- Cellwise numerical residual bounds yield a global inventory-defect
bound. A scientific certificate must still justify each supplied tolerance. -/
theorem global_residual_bound (mesh : Mesh Cell Edge)
    (flux : Edge → ℚ) (before after source boundaryIn boundaryOut tolerance : Cell → ℚ)
    (duration : ℚ)
    (localBound : ∀ cell,
      |after cell - afterStep mesh flux before source boundaryIn boundaryOut duration cell| ≤
        tolerance cell) :
    |(∑ cell : Cell, after cell) -
      ((∑ cell : Cell, before cell) + duration *
        ((∑ cell : Cell, source cell) +
         (∑ cell : Cell, boundaryIn cell) -
         (∑ cell : Cell, boundaryOut cell)))| ≤
      ∑ cell : Cell, tolerance cell := by
  rw [global_residual_identity mesh flux before after source boundaryIn boundaryOut duration]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun cell _ => localBound cell)

#print axioms total_outgoing
#print axioms total_incoming
#print axioms internal_flux_cancels
#print axioms global_inventory_balance
#print axioms global_inventory_from_local_balance
#print axioms moving_volume_field_balance
#print axioms global_residual_identity
#print axioms global_residual_bound

end GeoLean.Continuum.OrientedMeshConservation

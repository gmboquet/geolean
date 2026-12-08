import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! A source-bearing finite-volume conservation foundation on a periodic row.

The cell update below is the exact discrete field equation. Periodicity is
built into the choice of the first incoming flux: it is the last outgoing
flux. These results prove arithmetic conservation for any finite row. They do
not derive a constitutive flux, initial condition, numerical error bound, or
empirical accuracy from the field equation. Those are separate obligations.
-/

namespace GeoLean.Continuum.PeriodicFiniteVolumeConservation

structure Cell where
  before : ℚ
  outgoing : ℚ
  source : ℚ
  deriving DecidableEq, Repr

/-- The outgoing flux on the final face, or the supplied west flux if empty. -/
def lastOutgoing (west : ℚ) : List Cell → ℚ
  | [] => west
  | cell :: rest => lastOutgoing cell.outgoing rest

/-- The exact local finite-volume field-equation update. -/
def evolve (duration incoming : ℚ) : List Cell → List ℚ
  | [] => []
  | cell :: rest =>
      (cell.before + duration * (incoming - cell.outgoing + cell.source)) ::
      evolve duration cell.outgoing rest

def inventoryBefore (cells : List Cell) : ℚ := (cells.map Cell.before).sum
def integratedSource (cells : List Cell) : ℚ := (cells.map Cell.source).sum

/-- All internal face fluxes telescope; only two boundary faces and sources remain. -/
theorem evolve_sum (duration incoming : ℚ) (cells : List Cell) :
    (evolve duration incoming cells).sum =
      inventoryBefore cells + duration *
        (incoming - lastOutgoing incoming cells + integratedSource cells) := by
  induction cells generalizing incoming with
  | nil =>
      simp [evolve, inventoryBefore, integratedSource, lastOutgoing]
  | cons cell rest ih =>
      simp only [evolve, lastOutgoing, List.sum_cons, inventoryBefore,
        integratedSource, List.map_cons, ih]
      ring

/-- Choosing the last outgoing face as the first incoming face closes the row. -/
def periodicEvolve (duration : ℚ) (cells : List Cell) : List ℚ :=
  evolve duration (lastOutgoing 0 cells) cells

theorem lastOutgoing_idempotent (incoming : ℚ) (cells : List Cell) :
    lastOutgoing (lastOutgoing incoming cells) cells =
      lastOutgoing incoming cells := by
  cases cells with
  | nil => rfl
  | cons cell rest => rfl

/-- The closed row changes inventory only through its declared sources. -/
theorem periodic_inventory_balance (duration : ℚ) (cells : List Cell) :
    (periodicEvolve duration cells).sum =
      inventoryBefore cells + duration * integratedSource cells := by
  unfold periodicEvolve
  rw [evolve_sum, lastOutgoing_idempotent]
  ring

/-- A source-free closed row conserves the exact total inventory. -/
theorem periodic_source_free_conservation (duration : ℚ) (cells : List Cell)
    (zeroSources : ∀ cell ∈ cells, cell.source = 0) :
    (periodicEvolve duration cells).sum = inventoryBefore cells := by
  rw [periodic_inventory_balance]
  have sourceZero : integratedSource cells = 0 := by
    unfold integratedSource
    induction cells with
    | nil => simp
    | cons cell rest ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [zeroSources cell List.mem_cons_self]
        have restZero : ∀ selected ∈ rest, selected.source = 0 := by
          intro selected member
          exact zeroSources selected (List.mem_cons_of_mem _ member)
        simpa using ih restZero
  rw [sourceZero]
  ring

/-- The field equation and periodic topology alone do not select initial data:
both distinct inventories below are stationary solutions. -/
theorem distinct_stationary_initial_states (duration : ℚ) :
    periodicEvolve duration [{ before := 0, outgoing := 0, source := 0 }] = [0] ∧
    periodicEvolve duration [{ before := 1, outgoing := 0, source := 0 }] = [1] ∧
    (0 : ℚ) ≠ 1 := by
  simp [periodicEvolve, evolve, lastOutgoing]

/-- Two source-free realizations have the same closed two-cell domain,
initial inventory in each cell, and zero external boundary flux. The local
conservation update permits different internal transfers. A constitutive
transport relation is needed to determine the cellwise outcome. -/
def zeroInternalTransfer : List Cell :=
  [{ before := 1, outgoing := 0, source := 0 },
   { before := 0, outgoing := 0, source := 0 }]

def halfInternalTransfer : List Cell :=
  [{ before := 1, outgoing := 1 / 2, source := 0 },
   { before := 0, outgoing := 0, source := 0 }]

theorem same_initial_closed_boundary_distinct_internal_outcomes :
    (zeroInternalTransfer.map Cell.before = halfInternalTransfer.map Cell.before) ∧
    lastOutgoing 0 zeroInternalTransfer = 0 ∧
    lastOutgoing 0 halfInternalTransfer = 0 ∧
    periodicEvolve 1 zeroInternalTransfer = [1, 0] ∧
    periodicEvolve 1 halfInternalTransfer = [1 / 2, 1 / 2] ∧
    (periodicEvolve 1 zeroInternalTransfer).sum =
      (periodicEvolve 1 halfInternalTransfer).sum ∧
    periodicEvolve 1 zeroInternalTransfer ≠ periodicEvolve 1 halfInternalTransfer := by
  norm_num [zeroInternalTransfer, halfInternalTransfer, periodicEvolve,
    evolve, lastOutgoing]

#print axioms evolve_sum
#print axioms periodic_inventory_balance
#print axioms periodic_source_free_conservation
#print axioms distinct_stationary_initial_states
#print axioms same_initial_closed_boundary_distinct_internal_outcomes

end GeoLean.Continuum.PeriodicFiniteVolumeConservation

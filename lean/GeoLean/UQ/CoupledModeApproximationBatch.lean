import GeoLean.UQ.CoupledModeApproximationBridge
import GeoLean.General.ScientificTypes

/-! Retain a row for every original prior, mode and order direction. -/
namespace GeoLean.UQ.CoupledModeApproximationBatch

open GeoLean.General (SourceIndex)
open GeoLean.UQ.CoupledModeApproximation (Approximation Projection replay)
open GeoLean.UQ.CoupledModeApproximationBridge (OrderClaim originalBands orderMass outsideMass original_posterior_order)
open CalibratedPosteriorBounds (Direction)
open CalibratedPosteriorMixture (Prior)
open CoupledChronologyOriginals (Registration)
open CoupledHistoryOriginals (World)
open CoupledChronologyMixture (Rows rowsOK)
open CoupledChronologyPosteriorLaw (Family OrderTables orderChecks)
open CoupledChronologyComponentMeasure (lowerChecks)

structure Key where
  prior : String
  mode : String
  direction : Direction
  deriving DecidableEq

def roster (q : Registration) : List Key :=
  q.priors.flatMap fun prior =>
    q.windows.flatMap fun mode =>
      [Direction.before, .after, .tie].map fun direction => ⟨prior.1, mode.1, direction⟩

structure Entry where
  key : Key
  warrant : SourceIndex
  approximation : Approximation
  projection : Projection
  deriving DecidableEq

def Entry.check (q : Registration) (rows : Rows) (tables : OrderTables) (entry : Entry) : Bool :=
  match q.priors.lookup entry.key.prior with
  | none => false
  | some prior =>
    decide (replay (originalBands q rows tables prior entry.key.mode entry.key.direction) entry.approximation =
      some entry.projection)

structure Certificate (q : Registration) (rows : Rows) (tables : OrderTables) (entries : List Entry) : Prop where
  nonempty : 0 < entries.length
  exact_roster : entries.map Entry.key = roster q
  unique_keys : (roster q).Nodup
  exact_rows : entries.all (Entry.check q rows tables) = true

def check (q : Registration) (rows : Rows) (tables : OrderTables) (entries : List Entry) : Bool :=
  decide (0 < entries.length ∧ entries.map Entry.key = roster q ∧ (roster q).Nodup) &&
    entries.all (Entry.check q rows tables)

theorem checked_certificate {q : Registration} {rows : Rows} {tables : OrderTables} {entries : List Entry}
    (accepted : check q rows tables entries = true) : Certificate q rows tables entries := by
  obtain ⟨rosterChecked, exact⟩ := Bool.and_eq_true_iff.mp accepted
  obtain ⟨nonempty, rosterExact, unique⟩ := of_decide_eq_true rosterChecked
  exact ⟨nonempty, rosterExact, unique, exact⟩

theorem Certificate.retains_each_key {q : Registration} {rows : Rows} {tables : OrderTables} {entries : List Entry}
    (accepted : Certificate q rows tables entries) (prior : String × Prior) (adopted : prior ∈ q.priors)
    (mode : String × AffinePolygonMoments.Band) (retained : mode ∈ q.windows) (direction : Direction) :
    ∃ entry ∈ entries, entry.key = ⟨prior.1, mode.1, direction⟩ := by
  apply List.mem_map.mp
  rw [accepted.exact_roster]
  refine List.mem_flatMap.mpr ⟨prior, adopted, List.mem_flatMap.mpr ⟨mode, retained, ?_⟩⟩
  exact List.mem_map.mpr ⟨direction, by cases direction <;> simp, rfl⟩

theorem Entry.original_projection {q : Registration} {rows : Rows} {tables : OrderTables} {entry : Entry}
    (accepted : entry.check q rows tables = true) :
    ∃ prior, q.priors.lookup entry.key.prior = some prior ∧ (entry.key.prior, prior) ∈ q.priors ∧
      replay (originalBands q rows tables prior entry.key.mode entry.key.direction) entry.approximation =
        some entry.projection := by
  unfold Entry.check at accepted
  split at accepted
  · contradiction
  · rename_i prior found
    have adopted : (entry.key.prior, prior) ∈ q.priors := by
      obtain ⟨_, _, correspondence, _⟩ := List.lookup_eq_some_iff.mp found
      rw [correspondence]
      simp
    exact ⟨prior, found, adopted, of_decide_eq_true accepted⟩

variable {n : ℕ} {q : Registration} {lookup : String → String → Option (World n)}
  {rows : Rows} {tables : OrderTables} {entries : List Entry}

def Entry.Warranted (entry : Entry) (family : Family q lookup rows) (prior : Prior) : Prop :=
  entry.approximation.event.Warranted (orderMass family prior entry.key.mode entry.key.direction) ∧
    entry.approximation.other.Warranted (outsideMass family prior entry.key.mode entry.key.direction)

theorem Certificate.original_order_rows (checked : Certificate q rows tables entries)
    (dimension : n = 1 ∨ n = 2) (base : rowsOK q lookup rows = true)
    (nonnegative : lowerChecks rows = true) (orders : orderChecks q lookup rows tables = true)
    (family : Family q lookup rows) (entry : Entry) (retained : entry ∈ entries)
    (warranted : ∀ prior, q.priors.lookup entry.key.prior = some prior → entry.Warranted family prior) :
    ∃ prior, q.priors.lookup entry.key.prior = some prior ∧
      OrderClaim family prior entry.key.mode entry.key.direction entry.projection := by
  obtain ⟨prior, selected, adopted, exactRow⟩ :=
    Entry.original_projection (List.all_eq_true.mp checked.exact_rows entry retained)
  have error := warranted prior selected
  obtain ⟨result, exactResult, claim⟩ := original_posterior_order dimension base nonnegative orders
    family entry.key.prior prior adopted entry.key.mode entry.key.direction entry.approximation error.1 error.2
  have same : result = entry.projection := Option.some.inj (exactResult.symm.trans exactRow)
  exact ⟨prior, selected, same ▸ claim⟩

#print axioms checked_certificate
#print axioms Certificate.retains_each_key
#print axioms Certificate.original_order_rows

end GeoLean.UQ.CoupledModeApproximationBatch

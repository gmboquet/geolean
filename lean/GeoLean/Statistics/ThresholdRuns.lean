import Mathlib.Data.List.Chain
import Mathlib.Tactic

/-!
# Finite threshold events

Days are indexed consecutively from zero. A run covers a half-open
interval. Contiguous exceedance runs are screened for minimum length
before joining neighboring qualified runs across short gaps.
-/

namespace GeoLean.Statistics.ThresholdRuns

/-- A nonempty consecutive group in the order supplied by the record. -/
structure Group (α : Type*) where
  first : α
  rest : List α

def Group.members (group : Group α) : List α :=
  group.first :: group.rest

def Group.last (group : Group α) : α :=
  group.rest.getLastD group.first

/-- Segment an ordered record at successive pairs for which `join` is false. -/
def segmentFrom (join : α → α → Bool) (first : α) :
    List α → Group α × List (Group α)
  | [] => (⟨first, []⟩, [])
  | next :: rest =>
      let (group, groups) := segmentFrom join next rest
      if join first next then
        (⟨first, group.members⟩, groups)
      else
        (⟨first, []⟩, group :: groups)

def segment (join : α → α → Bool) : List α → List (Group α)
  | [] => []
  | a :: as =>
      let (group, groups) := segmentFrom join a as
      group :: groups

theorem segmentFrom_first (join : α → α → Bool) (first : α) (rest : List α) :
    (segmentFrom join first rest).1.first = first := by
  cases rest with
  | nil => rfl
  | cons next rest =>
    simp only [segmentFrom]
    split <;> rfl

theorem segment_preserves_record (join : α → α → Bool) (record : List α) :
    (segment join record).flatMap Group.members = record := by
  have fromStart (rest : List α) (first : α) :
      let (group, groups) := segmentFrom join first rest
      group.members ++ groups.flatMap Group.members = first :: rest := by
    induction rest generalizing first with
    | nil => simp [segmentFrom, Group.members]
    | cons next rest ih =>
      simp only [segmentFrom]
      split <;>
        simpa [Group.members, List.flatMap_cons] using congrArg (List.cons first) (ih next)
  cases record with
  | nil => rfl
  | cons first rest => simpa [segment, List.flatMap_cons] using fromStart rest first

theorem segment_groups_joined (join : α → α → Bool) (record : List α) :
    ∀ group ∈ segment join record, group.members.IsChain (fun a b => join a b = true) := by
  have fromStart (rest : List α) (first : α) :
      let (group, groups) := segmentFrom join first rest
      ∀ g ∈ group :: groups, g.members.IsChain (fun a b => join a b = true) := by
    induction rest generalizing first with
    | nil => simp [segmentFrom, Group.members]
    | cons next rest ih =>
      let group := (segmentFrom join next rest).1
      let groups := (segmentFrom join next rest).2
      have hfirst : group.first = next := segmentFrom_first join next rest
      have htail := ih next
      change ∀ g ∈ (if join first next then (Group.mk first group.members, groups)
        else (Group.mk first [], group :: groups)).1 ::
          (if join first next then (Group.mk first group.members, groups)
           else (Group.mk first [], group :: groups)).2, _
      by_cases hj : join first next
      · simp only [hj, if_true, List.mem_cons]
        intro g hg
        rcases hg with rfl | hg
        · change (first :: group.first :: group.rest).IsChain _
          exact List.IsChain.cons_cons (hfirst ▸ hj) (htail group (by simp [group]))
        · exact htail g (List.mem_cons_of_mem _ hg)
      · simp only [hj, Bool.false_eq_true, if_false, List.mem_cons]
        intro g hg
        rcases hg with rfl | hg
        · simp [Group.members]
        · exact htail g (by simpa only [List.mem_cons] using hg)
  cases record with
  | nil => simp [segment]
  | cons first rest => exact fromStart rest first

/-- Every cut is required by the adjacency rule. Together with the
within-group condition this makes each group maximal in the record. -/
theorem segment_boundaries_separate (join : α → α → Bool) (record : List α) :
    (segment join record).IsChain (fun a b => join a.last b.first = false) := by
  let separated (a b : Group α) := join a.last b.first = false
  have fromStart (rest : List α) (first : α) :
      let (group, groups) := segmentFrom join first rest
      (group :: groups).IsChain separated := by
    induction rest generalizing first with
    | nil => simp [segmentFrom]
    | cons next rest ih =>
      let group := (segmentFrom join next rest).1
      let groups := (segmentFrom join next rest).2
      have hfirst : group.first = next := segmentFrom_first join next rest
      have htail : (group :: groups).IsChain separated := ih next
      have hlast : (Group.mk first group.members).last = group.last := by
        exact List.getLastD_cons
      change ((if join first next then (Group.mk first group.members, groups)
        else (Group.mk first [], group :: groups)).1 ::
          (if join first next then (Group.mk first group.members, groups)
           else (Group.mk first [], group :: groups)).2).IsChain separated
      by_cases hj : join first next
      · simp only [hj, if_true, List.isChain_cons']
        exact ⟨by intro g hg; simpa [separated, hlast] using
          (List.isChain_cons'.1 htail).1 g hg, htail.tail⟩
      · simp only [hj, Bool.false_eq_true, if_false]
        exact List.IsChain.cons_cons (by simpa [separated, Group.last, hfirst] using hj) htail
  cases record with
  | nil => simp [segment]
  | cons first rest => exact fromStart rest first

structure Window where
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

def Window.duration (days : Window) : Nat :=
  days.stop - days.start

def exceedanceRuns (hot : List Bool) : List Window :=
  let indices := (List.range hot.length).filter fun day => hot[day]?.getD false
  (segment (fun previous next => next == previous + 1) indices).map fun group =>
    ⟨group.first, group.last + 1⟩

def events (minRun maxGap : Nat) (hot : List Bool) : List Window :=
  let qualified := (exceedanceRuns hot).filter fun run => minRun ≤ run.duration
  (segment (fun before after => after.start ≤ before.stop + maxGap) qualified).map
    fun group => ⟨group.first.start, group.last.stop⟩

/-- For a half-open prior run, the number of intervening days is the
difference between its end and the next start. -/
theorem join_iff_within_gap (before after : Window) (maxGap : Nat) :
    after.start ≤ before.stop + maxGap ↔ after.start - before.stop ≤ maxGap := by
  omega

#print axioms segment_preserves_record
#print axioms segment_groups_joined
#print axioms segment_boundaries_separate
#print axioms join_iff_within_gap

end GeoLean.Statistics.ThresholdRuns

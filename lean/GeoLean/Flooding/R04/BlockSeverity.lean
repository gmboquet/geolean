import GeoLean.General.ScientificTypes
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Finite severity and no-flood controls on a registered dependency partition.
The adopter supplies the authenticated original slots and interval witnesses. -/
namespace GeoLean.Flooding.R04.BlockSeverity

open GeoLean.General

structure Band where
  lower : ℚ
  upper : ℚ
  deriving DecidableEq

def Band.admissible (band : Band) : Bool := decide (0 ≤ band.lower ∧ band.lower ≤ band.upper)

def lowerReaches (threshold : ℚ) : Option Band → Bool
  | none => false
  | some band => decide (threshold ≤ band.lower)

def upperBelow (threshold : ℚ) : Option Band → Bool
  | none => false
  | some band => decide (band.upper < threshold)

inductive Threshold where
  | reaches
  | below
  | unresolved
  deriving DecidableEq

def classifyThreshold (bands : List (Option Band)) (threshold : ℚ) : Threshold :=
  if bands.any (lowerReaches threshold) then .reaches
  else if bands.isEmpty then .unresolved
  else if bands.all (upperBelow threshold) then .below
  else .unresolved

theorem below_requires_all_slots {bands : List (Option Band)} {threshold : ℚ}
    (below : classifyThreshold bands threshold = .below) :
    bands ≠ [] ∧ ∀ entry ∈ bands, ∃ band, entry = some band ∧ band.upper < threshold := by
  unfold classifyThreshold at below
  split at below
  · cases below
  · split at below
    · cases below
    · rename_i notEmpty
      split at below
      · rename_i allBelow
        refine ⟨?_, ?_⟩
        · intro empty
          subst bands
          exact notEmpty rfl
        · intro entry member
          have checked := List.all_eq_true.mp allBelow entry member
          cases entry with
          | none => cases checked
          | some band => exact ⟨band, rfl, of_decide_eq_true checked⟩
      · cases below

theorem missing_precludes_below {bands : List (Option Band)} {threshold : ℚ}
    (missing : none ∈ bands) : classifyThreshold bands threshold ≠ .below := by
  intro below
  obtain ⟨_, impossible, _⟩ := (below_requires_all_slots below).2 none missing
  cases impossible

inductive Severity where
  | extreme
  | belowExtreme
  | noFlood
  | unresolved
  deriving DecidableEq

inductive Stratum where
  | extremeCandidate
  | noFloodControl
  deriving DecidableEq

def Stratum.requiredSeverity : Stratum → Severity
  | .extremeCandidate => .extreme
  | .noFloodControl => .noFlood

structure Envelope where
  original : SourceIndex
  depths : List (Option Band)
  discharges : List (Option Band)
  deriving DecidableEq

def Envelope.occurrence (event : Envelope) (wet : ℚ) : Threshold := classifyThreshold event.depths wet

def Envelope.severity (event : Envelope) (wet extreme : ℚ) : Severity :=
  match event.occurrence wet, classifyThreshold event.discharges extreme with
  | .below, _ => .noFlood
  | .reaches, .reaches => .extreme
  | .reaches, .below => .belowExtreme
  | _, _ => .unresolved

inductive Decision where
  | within
  | unresolved
  | adverse
  deriving DecidableEq

def Decision.lower : Decision → ℕ
  | .adverse => 1
  | _ => 0

def Decision.upper : Decision → ℕ
  | .within => 0
  | _ => 1

def Decision.merge : Decision → Decision → Decision
  | .adverse, _ | _, .adverse => .adverse
  | .unresolved, _ | _, .unresolved => .unresolved
  | .within, .within => .within

theorem Decision.merge_lower (a b : Decision) : (a.merge b).lower = max a.lower b.lower := by
  cases a <;> cases b <;> decide

theorem Decision.merge_upper (a b : Decision) : (a.merge b).upper = max a.upper b.upper := by
  cases a <;> cases b <;> decide

def compareSeverity (observed predicted : Severity) : Decision :=
  if observed = .unresolved ∨ predicted = .unresolved then .unresolved
  else if observed = predicted then .within else .adverse

structure Member where
  name : String
  clock : SourceIndex
  depthProtocol : SourceIndex
  hydrographProtocol : SourceIndex
  stratum : Stratum
  wetThreshold : ℚ
  extremeThreshold : ℚ
  depthSlots : ℕ
  dischargeSlots : ℕ
  candidate : Envelope
  reference : Envelope
  observed : Envelope
  deriving DecidableEq

def Member.valid (member : Member) : Bool :=
  let supported := fun event : Envelope =>
    decide (event.depths.length = member.depthSlots ∧ event.discharges.length = member.dischargeSlots) &&
      (event.depths ++ event.discharges).all (fun band => (band.map Band.admissible).getD true)
  decide (member.name ≠ "" ∧ 0 < member.depthSlots ∧ 0 < member.dischargeSlots ∧
    0 < member.wetThreshold ∧ 0 < member.extremeThreshold) &&
    supported member.candidate && supported member.reference && supported member.observed

def Member.severityDecision (m : Member) : Decision :=
  let observed := m.observed.severity m.wetThreshold m.extremeThreshold
  let predicted := m.candidate.severity m.wetThreshold m.extremeThreshold
  let membership := compareSeverity observed m.stratum.requiredSeverity
  let comparison := match m.observed.occurrence m.wetThreshold, m.candidate.occurrence m.wetThreshold with
    | .below, .reaches | .reaches, .below => .adverse
    | _, _ => compareSeverity observed predicted
  membership.merge comparison

def Member.noFloodDecision (m : Member) : Decision :=
  match m.observed.occurrence m.wetThreshold, m.candidate.occurrence m.wetThreshold with
  | .reaches, _ | _, .reaches => .adverse
  | .below, .below => .within
  | _, _ => .unresolved

theorem Member.no_flood_within_iff (m : Member) :
    m.noFloodDecision = .within ↔
      m.observed.occurrence m.wetThreshold = .below ∧ m.candidate.occurrence m.wetThreshold = .below := by
  cases observed : m.observed.occurrence m.wetThreshold <;>
    cases predicted : m.candidate.occurrence m.wetThreshold <;>
    simp [noFloodDecision, observed, predicted]

def worst (members : List Decision) : Decision := members.foldr Decision.merge .within

/-- A component's worst-member band encloses the maximum of the original
simultaneously realized member losses. -/
theorem worst_encloses (members : List (Decision × ℕ))
    (enclosed : ∀ row ∈ members, row.1.lower ≤ row.2 ∧ row.2 ≤ row.1.upper) :
    (worst (members.map Prod.fst)).lower ≤ (members.map Prod.snd).foldr max 0 ∧
    (members.map Prod.snd).foldr max 0 ≤ (worst (members.map Prod.fst)).upper := by
  induction members with
  | nil => decide
  | cons row rest ih =>
    have head := enclosed row (by simp)
    have tail := ih (fun item located => enclosed item (by simp [located]))
    change (row.1.merge (worst (rest.map Prod.fst))).lower ≤ max row.2 ((rest.map Prod.snd).foldr max 0) ∧
      max row.2 ((rest.map Prod.snd).foldr max 0) ≤ (row.1.merge (worst (rest.map Prod.fst))).upper
    rw [Decision.merge_lower, Decision.merge_upper]
    exact ⟨max_le_max head.1 tail.1, max_le_max head.2 tail.2⟩

structure Cohort where
  registration : SourceIndex
  roster : SourceIndex
  analysis : SourceIndex
  publication : SourceIndex
  blocks : List (List Member)
  extremeBlockCount : ℕ
  noFloodBlockCount : ℕ
  deriving DecidableEq

def Cohort.components (selected : Cohort) (stratum : Stratum) (assess : Member → Decision) :
    List (ℕ × Decision) :=
  selected.blocks.zipIdx.filterMap fun (block, index) =>
    let chosen := block.filter fun m => decide (m.stratum = stratum)
    if chosen.isEmpty then none else some (index, worst (chosen.map assess))

def Cohort.Vetted (selected : Cohort) : Prop :=
  selected.blocks.all (fun block => !block.isEmpty && block.all Member.valid) = true ∧
  (selected.blocks.flatten.map Member.name).Nodup ∧
  0 < selected.extremeBlockCount ∧ 0 < selected.noFloodBlockCount ∧
  (selected.components .extremeCandidate Member.severityDecision).length = selected.extremeBlockCount ∧
  (selected.components .noFloodControl Member.severityDecision).length = selected.noFloodBlockCount ∧
  (selected.components .noFloodControl Member.noFloodDecision).length = selected.noFloodBlockCount

instance (selected : Cohort) : Decidable selected.Vetted := by
  unfold Cohort.Vetted
  infer_instance

structure Checked (selected received : Cohort) : Type where
  original : received = selected
  vetted : selected.Vetted

def check (selected received : Cohort) : Option (Checked selected received) :=
  if valid : received = selected ∧ selected.Vetted then some ⟨valid.1, valid.2⟩ else none

theorem check_accepts (selected received : Cohort) :
    (check selected received).isSome = true ↔ received = selected ∧ selected.Vetted := by
  unfold check
  split <;> simp_all

theorem Checked.retains_registered_block_counts {selected received : Cohort} (checked : Checked selected received) :
    received.roster = selected.roster ∧ received.blocks = selected.blocks ∧
    (selected.components .extremeCandidate Member.severityDecision).length = selected.extremeBlockCount ∧
    (selected.components .noFloodControl Member.severityDecision).length = selected.noFloodBlockCount ∧
    (selected.components .noFloodControl Member.noFloodDecision).length = selected.noFloodBlockCount :=
  ⟨congrArg Cohort.roster checked.original, congrArg Cohort.blocks checked.original, checked.vetted.2.2.2.2⟩

def meanBounds (components : List Decision) : ℚ × ℚ :=
  ((components.map Decision.lower).sum / (components.length : ℚ),
    (components.map Decision.upper).sum / (components.length : ℚ))

private theorem sums_enclose (rows : List (Decision × ℕ))
    (enclosed : ∀ row ∈ rows, row.1.lower ≤ row.2 ∧ row.2 ≤ row.1.upper) :
    (rows.map (fun row => row.1.lower)).sum ≤ (rows.map Prod.snd).sum ∧
      (rows.map Prod.snd).sum ≤ (rows.map (fun row => row.1.upper)).sum := by
  induction rows with
  | nil => decide
  | cons row rest ih =>
    have head := enclosed row (by simp)
    have tail := ih (fun item located => enclosed item (by simp [located]))
    exact ⟨Nat.add_le_add head.1 tail.1, Nat.add_le_add head.2 tail.2⟩

/-- Equal weight applies to the paired component list, with the same denominator
for the computed and realized loss totals. -/
theorem equal_weight_mean_encloses (rows : List (Decision × ℕ))
    (enclosed : ∀ row ∈ rows, row.1.lower ≤ row.2 ∧ row.2 ≤ row.1.upper) :
    (meanBounds (rows.map Prod.fst)).1 ≤ (rows.map Prod.snd).sum / (rows.length : ℚ) ∧
      (rows.map Prod.snd).sum / (rows.length : ℚ) ≤ (meanBounds (rows.map Prod.fst)).2 := by
  obtain ⟨lower, upper⟩ := sums_enclose rows enclosed
  simp only [meanBounds, List.map_map, List.length_map, Function.comp_def]
  exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast lower) (by positivity),
    div_le_div_of_nonneg_right (by exact_mod_cast upper) (by positivity)⟩

#print axioms below_requires_all_slots
#print axioms missing_precludes_below
#print axioms Member.no_flood_within_iff
#print axioms worst_encloses
#print axioms check_accepts
#print axioms Checked.retains_registered_block_counts
#print axioms equal_weight_mean_encloses

end GeoLean.Flooding.R04.BlockSeverity

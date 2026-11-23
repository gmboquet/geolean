import GeoLean.Validation.DatedControlGroupAlternatives
import Mathlib.Data.List.Forall2

/-! Enumerate every ordered choice of original alternatives in one registered
group after checking the complete control roster and the branch limit. -/
namespace GeoLean.Validation.DatedControls

open GeoLean.General (SourceIndex)
open SharedBiasOriginals (Document)

structure ControlChoices {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} (release : CheckedRelease study publication manifest) (parameter : ℚ) where
  control : Control
  permit : DatePermit release control
  {epochBytes : Document}
  {basisBytes : Document}
  {basisEvidence : List Document}
  {epoch : EpochCertificate selected.scope epochBytes limits}
  basis : CheckedBasis selected.scope control selected.adoptedAt epoch basisBytes basisEvidence
  {reference : Option DateReadingReference}
  {raw : Option Document}
  reading : DateReadout selected control basis.decoded.val limits reference raw
  released : permit.entry.reading = reference
  {mechanismBytes : Document}
  {evidence : List Document}
  {mechanismLimits : GeoLean.Wire.Limits}
  mechanism : CheckedMechanism selected.scope control selected.adoptedAt mechanismBytes evidence mechanismLimits
  {archive : Document}
  {locationBytes : Document}
  horizon : CheckedHorizon selected.scope control.location archive locationBytes
  supported : horizon.projected.parameterSupport.1 ≤ parameter ∧ parameter ≤ horizon.projected.parameterSupport.2

def ControlChoices.rows {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest} {parameter : ℚ}
    (choices : ControlChoices release parameter) : List (GroupRow release parameter) :=
  choices.reading.groupAlternatives choices.permit choices.basis choices.released choices.mechanism choices.horizon
    parameter choices.supported

theorem ControlChoices.rows_control {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest} {parameter : ℚ}
    (choices : ControlChoices release parameter) {row : GroupRow release parameter} (enrolled : row ∈ choices.rows) :
    row.control = choices.control :=
  choices.reading.groupAlternatives_control choices.permit choices.basis choices.released choices.mechanism
    choices.horizon parameter choices.supported enrolled

theorem ControlChoices.rows_nonempty {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest} {parameter : ℚ}
    (choices : ControlChoices release parameter) : choices.rows ≠ [] := by
  intro empty
  have identities := choices.reading.groupAlternatives_identities choices.permit choices.basis choices.released
    choices.mechanism choices.horizon parameter choices.supported
  change choices.rows.map GroupRow.modeIdentity = choices.reading.modeIdentities at identities
  rw [empty] at identities
  exact choices.reading.modeIdentities_nonempty identities.symm

def choiceProduct {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | first :: rest =>
    let suffixes := choiceProduct rest
    first.flatMap (fun row => suffixes.map (row :: ·))

def choiceCount {α : Type} : List (List α) → ℕ
  | [] => 1
  | first :: rest => first.length * choiceCount rest

theorem choiceProduct_mem {α : Type} (rosters : List (List α)) (branch : List α) :
    branch ∈ choiceProduct rosters ↔ List.Forall₂ (fun row roster => row ∈ roster) branch rosters := by
  induction rosters generalizing branch with
  | nil => cases branch <;> simp [choiceProduct]
  | cons first rest ih =>
    cases branch with
    | nil => simp [choiceProduct]
    | cons row tail =>
      simp [choiceProduct, ih, List.forall₂_cons]

theorem choiceProduct_count {α : Type} (rosters : List (List α)) :
    (choiceProduct rosters).length = choiceCount rosters := by
  induction rosters with
  | nil => rfl
  | cons first rest ih =>
    simp [choiceProduct, choiceCount, List.length_flatMap, ih]

private theorem branchControls {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest} {parameter : ℚ}
    (rosters : List (ControlChoices release parameter)) (branch : List (GroupRow release parameter))
    (enrolled : List.Forall₂ (fun row choices => row ∈ choices.rows) branch rosters) :
    branch.map GroupRow.control = rosters.map ControlChoices.control := by
  induction enrolled with
  | nil => rfl
  | @cons row choices _ _ present _ ih =>
    simp only [List.map_cons, choices.rows_control present, ih]

structure CheckedGroupCombinations {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} (release : CheckedRelease study publication manifest) (parameter : ℚ)
    (group : SourceIndex) (cap : ℕ) where
  rosters : List (ControlChoices release parameter)
  nonempty : rosters ≠ []
  exact_roster : rosters.map ControlChoices.control = groupControls study.decoded.val group
  bounded_count : choiceCount (rosters.map ControlChoices.rows) ≤ cap

inductive GroupCombinationFailure
  | absentGroup
  | rosterMismatch
  | branchLimit (required : ℕ) (cap : ℕ)
  deriving DecidableEq, Repr

def checkGroupCombinations {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest} {parameter : ℚ}
    (group : SourceIndex) (cap : ℕ) (rosters : List (ControlChoices release parameter)) :
    Except GroupCombinationFailure (CheckedGroupCombinations release parameter group cap) :=
  match rosters with
  | [] => .error .absentGroup
  | first :: rest =>
    let choices := first :: rest
    if exact : choices.map ControlChoices.control = groupControls study.decoded.val group then
      let required := choiceCount (choices.map ControlChoices.rows)
      if bounded : required ≤ cap then .ok ⟨choices, List.cons_ne_nil first rest, exact, bounded⟩
      else .error (.branchLimit required cap)
    else .error .rosterMismatch

def CheckedGroupCombinations.branches
    {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest} {parameter group cap}
    (checked : CheckedGroupCombinations release parameter group cap) : List (CheckedGroup release parameter group) :=
  let combinations := choiceProduct (checked.rosters.map ControlChoices.rows)
  combinations.attach.map fun (output : {rows // rows ∈ combinations}) =>
    have enrolled := (choiceProduct_mem _ _).mp output.property
    have roster := branchControls checked.rosters output.val (List.forall₂_map_right_iff.mp enrolled)
    have nonempty : output.val ≠ [] := by
      intro empty
      have lengths := congrArg List.length roster
      simp only [empty, List.length_map, List.length_nil] at lengths
      exact checked.nonempty (List.length_eq_zero_iff.mp lengths.symm)
    ⟨output.val, nonempty, roster.trans checked.exact_roster⟩

theorem CheckedGroupCombinations.branchRows
    {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest} {parameter group cap}
    (checked : CheckedGroupCombinations release parameter group cap) :
    checked.branches.map CheckedGroup.rows = choiceProduct (checked.rosters.map ControlChoices.rows) := by
  rw [CheckedGroupCombinations.branches, List.map_map]
  exact List.attach_map_subtype_val _

theorem CheckedGroupCombinations.branches_exact
    {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest} {parameter group cap}
    (checked : CheckedGroupCombinations release parameter group cap) (rows : List (GroupRow release parameter)) :
    rows ∈ checked.branches.map CheckedGroup.rows ↔
      List.Forall₂ (fun row choices => row ∈ choices.rows) rows checked.rosters := by
  rw [checked.branchRows, choiceProduct_mem, List.forall₂_map_right_iff]

theorem CheckedGroupCombinations.branches_bounded
    {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest} {parameter group cap}
    (checked : CheckedGroupCombinations release parameter group cap) : checked.branches.length ≤ cap := by
  have count := congrArg List.length checked.branchRows
  rw [List.length_map, choiceProduct_count] at count
  exact count ▸ checked.bounded_count

#print axioms ControlChoices.rows_nonempty
#print axioms choiceProduct_mem
#print axioms choiceProduct_count
#print axioms CheckedGroupCombinations.branches_exact
#print axioms CheckedGroupCombinations.branches_bounded

end GeoLean.Validation.DatedControls

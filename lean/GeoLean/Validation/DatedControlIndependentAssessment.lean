import GeoLean.Validation.DatedControlGroupAssessment

/-! Keep prospective independent controls separate from fitting, calibration
and tuned controls when evaluating a shared correction. -/
namespace GeoLean.Validation.DatedControls

open SharedSystematicConsistency (Band realBand)

def GroupRow.releasedReference {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest} {parameter : ℚ} :
    GroupRow release parameter → Option DateReadingReference
  | .missing _ _ _ => none
  | .original _ permit _ _ _ _ _ _ _ _ => permit.entry.reading

theorem GroupRow.independent_reference_time
    {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest} {parameter : ℚ}
    (row : GroupRow release parameter) {reference : DateReadingReference}
    (independent : row.control.role = .independent) (present : row.releasedReference = some reference) :
    selected.adoptedAt < reference.availableAt ∧ reference.availableAt ≤ publication.publishedAt := by
  cases row with
  | missing => cases present
  | original _ permit _ _ _ _ _ _ _ _ => exact permit.independent_time independent present

def CheckedGroup.independentRows
    {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest} {parameter group}
    (checked : CheckedGroup release parameter group) : List (GroupRow release parameter) :=
  checked.rows.filter (fun row => row.control.role.reserved)

theorem CheckedGroup.independentRows_exact
    {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest} {parameter group}
    (checked : CheckedGroup release parameter group) :
    checked.independentRows.map GroupRow.control =
      (groupControls study.decoded.val group).filter (fun control => control.role.reserved) := by
  rw [← checked.exact_roster, List.filter_map]
  rfl

theorem CheckedGroup.mem_independentRows
    {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest} {parameter group}
    (checked : CheckedGroup release parameter group) (row : GroupRow release parameter) :
    row ∈ checked.independentRows ↔ row ∈ checked.rows ∧ row.control.role = .independent := by
  simp [CheckedGroup.independentRows, DateRole.reserved]

/-- A group with no independent controls has no independent decision.
Released absences in a nonempty independent roster remain explicit. -/
def CheckedGroup.independentDecision
    {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest} {parameter group}
    (checked : CheckedGroup release parameter group) : Option GroupDecision :=
  match checked.independentRows with
  | [] => none
  | first :: rest => some (decideGroupRows (first :: rest))

theorem CheckedGroup.independentDecision_absent
    {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest} {parameter group}
    (checked : CheckedGroup release parameter group) :
    checked.independentDecision = none ↔
      (groupControls study.decoded.val group).filter (fun control => control.role.reserved) = [] := by
  rw [← checked.independentRows_exact]
  unfold CheckedGroup.independentDecision
  cases checked.independentRows <;> simp

theorem CheckedGroup.independentDecision_possible
    {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest} {parameter group}
    (checked : CheckedGroup release parameter group) {range : Band}
    (result : checked.independentDecision = some (.possible range)) :
    (range.1 : ℝ) ∈ realBand range ∧
      ∀ row ∈ checked.rows, row.control.role = .independent → row.Supports (range.1 : ℝ) := by
  unfold CheckedGroup.independentDecision at result
  cases roster : checked.independentRows with
  | nil => simp [roster] at result
  | cons first rest =>
    rw [roster] at result
    have supported := decideGroupRows_possible_at_lower (first :: rest) (Option.some.inj result)
    refine ⟨supported.1, fun row present independent => supported.2 row ?_⟩
    exact roster ▸ (checked.mem_independentRows row).mpr ⟨present, independent⟩

theorem CheckedGroup.independentDecision_adverse
    {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest} {parameter group}
    (checked : CheckedGroup release parameter group) {range : Band}
    (result : checked.independentDecision = some (.adverse range)) :
    ¬ ∃ bias, ∀ row ∈ checked.independentRows, row.Supports bias := by
  unfold CheckedGroup.independentDecision at result
  cases roster : checked.independentRows with
  | nil => simp [roster] at result
  | cons first rest =>
    rw [roster] at result
    exact decideGroupRows_adverse (first :: rest) (Option.some.inj result)

def CheckedGroupCombinations.independentDecisions
    {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest} {parameter group cap}
    (checked : CheckedGroupCombinations release parameter group cap) :
    List (CheckedGroup release parameter group × Option GroupDecision) :=
  checked.branches.map (fun branch => (branch, branch.independentDecision))

#print axioms GroupRow.independent_reference_time
#print axioms CheckedGroup.independentRows_exact
#print axioms CheckedGroup.mem_independentRows
#print axioms CheckedGroup.independentDecision_absent
#print axioms CheckedGroup.independentDecision_possible
#print axioms CheckedGroup.independentDecision_adverse

end GeoLean.Validation.DatedControls

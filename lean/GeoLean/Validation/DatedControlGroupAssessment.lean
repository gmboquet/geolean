import GeoLean.Validation.DatedControlGroupCombinations

/-! Assess the complete branch roster at one fixed archive coordinate.
The first complete compatible branch carries a rational witness. An
adverse assessment requires an adverse result on every branch. -/
namespace GeoLean.Validation.DatedControls

open SharedSystematicConsistency (Band realBand)

private theorem choiceCount_positive {α : Type} (rosters : List (List α))
    (nonempty : ∀ roster ∈ rosters, roster ≠ []) : 0 < choiceCount rosters := by
  induction rosters with
  | nil => exact Nat.one_pos
  | cons first rest ih =>
    exact Nat.mul_pos (List.length_pos_iff.mpr (nonempty first List.mem_cons_self))
      (ih fun roster present => nonempty roster (List.mem_cons_of_mem _ present))

theorem CheckedGroupCombinations.branches_nonempty
    {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest} {parameter group cap}
    (checked : CheckedGroupCombinations release parameter group cap) : checked.branches ≠ [] := by
  have count := congrArg List.length checked.branchRows
  rw [List.length_map, choiceProduct_count] at count
  have positive := choiceCount_positive (checked.rosters.map ControlChoices.rows) (by
    intro roster present
    obtain ⟨choices, _, rfl⟩ := List.mem_map.mp present
    exact choices.rows_nonempty)
  exact List.length_pos_iff.mp (count ▸ positive)

inductive GroupAssessment (Branch : Type) where
  | possible (branch : Branch) (bias : ℚ)
  | adverse
  | incomplete

private def GroupDecision.isAdverse : GroupDecision → Bool
  | .adverse _ => true
  | _ => false

private def GroupDecision.witness : GroupDecision → Option ℚ
  | .possible range => some range.1
  | _ => none

private theorem GroupDecision.witness_exact {decision : GroupDecision} {bias : ℚ}
    (found : decision.witness = some bias) : ∃ range, decision = .possible range ∧ bias = range.1 := by
  cases decision with
  | possible range => exact ⟨range, rfl, (Option.some.inj found).symm⟩
  | adverse _ | incomplete _ => cases found

def CheckedGroupCombinations.assessment
    {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest} {parameter group cap}
    (checked : CheckedGroupCombinations release parameter group cap) :
    GroupAssessment (CheckedGroup release parameter group) :=
  let results := checked.branches.map (fun branch => (branch, branch.decision))
  match results.findSome? (fun (branch, decision) => decision.witness.map (branch, ·)) with
  | some (branch, bias) => .possible branch bias
  | none => if results.all (fun result => result.2.isAdverse) then .adverse else .incomplete

theorem CheckedGroupCombinations.assessment_possible
    {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest} {parameter group cap}
    (checked : CheckedGroupCombinations release parameter group cap)
    {branch : CheckedGroup release parameter group} {bias : ℚ}
    (result : checked.assessment = .possible branch bias) :
    branch ∈ checked.branches ∧ ∃ range, branch.decision = .possible range ∧
      (bias : ℝ) ∈ realBand range ∧ ∀ row ∈ branch.rows, row.Supports (bias : ℝ) := by
  unfold CheckedGroupCombinations.assessment at result
  dsimp only at result
  split at result
  · rename_i exactBranch
    cases result
    obtain ⟨pair, enrolled, exact⟩ := List.exists_of_findSome?_eq_some exactBranch
    obtain ⟨prior, original, origins⟩ := List.mem_map.mp enrolled
    cases origins
    obtain ⟨value, selection, actual⟩ := Option.map_eq_some_iff.mp exact
    cases actual
    obtain ⟨range, mode, rfl⟩ := GroupDecision.witness_exact selection
    exact ⟨original, range, mode, prior.possible_at_lower mode⟩
  · split at result <;> contradiction

theorem CheckedGroupCombinations.assessment_adverse
    {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest} {parameter group cap}
    (checked : CheckedGroupCombinations release parameter group cap)
    (result : checked.assessment = .adverse) :
    checked.branches ≠ [] ∧
      ∀ branch ∈ checked.branches, ¬ ∃ bias, ∀ row ∈ branch.rows, row.Supports bias := by
  refine ⟨checked.branches_nonempty, fun branch enrolled => ?_⟩
  unfold CheckedGroupCombinations.assessment at result
  dsimp only at result
  split at result
  · contradiction
  · split at result
    · rename_i allAdverse
      have inResults : (branch, branch.decision) ∈ checked.branches.map (fun branch => (branch, branch.decision)) :=
        List.mem_map.mpr ⟨branch, enrolled, rfl⟩
      have adverse := List.all_eq_true.mp allAdverse _ inResults
      cases decision : branch.decision with
      | possible _ | incomplete _ => simp [GroupDecision.isAdverse, decision] at adverse
      | adverse _ => exact branch.adverse_sound decision
    · contradiction

theorem CheckedGroupCombinations.assessment_incomplete
    {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest} {parameter group cap}
    (checked : CheckedGroupCombinations release parameter group cap)
    (result : checked.assessment = .incomplete) :
    (∀ branch ∈ checked.branches, ∀ range, branch.decision ≠ .possible range) ∧
      ∃ branch ∈ checked.branches, ∃ overlap, branch.decision = .incomplete overlap := by
  unfold CheckedGroupCombinations.assessment at result
  dsimp only at result
  split at result
  · contradiction
  · rename_i noWitness
    split at result
    · contradiction
    · rename_i notAllAdverse
      have noPossible : ∀ branch ∈ checked.branches, ∀ range, branch.decision ≠ .possible range := by
        intro branch enrolled range possible
        have inResults : (branch, branch.decision) ∈
            checked.branches.map (fun branch => (branch, branch.decision)) :=
          List.mem_map.mpr ⟨branch, enrolled, rfl⟩
        have absent := List.findSome?_eq_none_iff.mp noWitness _ inResults
        simp [possible, GroupDecision.witness] at absent
      refine ⟨noPossible, ?_⟩
      by_contra missing
      apply notAllAdverse
      apply List.all_eq_true.mpr
      intro pair present
      obtain ⟨branch, enrolled, rfl⟩ := List.mem_map.mp present
      cases decision : branch.decision with
      | possible range => exact (noPossible branch enrolled range decision).elim
      | incomplete overlap => exact (missing ⟨branch, enrolled, overlap, decision⟩).elim
      | adverse _ => rfl

#print axioms CheckedGroupCombinations.branches_nonempty
#print axioms CheckedGroupCombinations.assessment_possible
#print axioms CheckedGroupCombinations.assessment_adverse
#print axioms CheckedGroupCombinations.assessment_incomplete

end GeoLean.Validation.DatedControls

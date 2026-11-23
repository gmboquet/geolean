import GeoLean.Validation.DatedControlHorizonSystematic

/-! One branch of a registered systematic group chooses a mode for
each released original. Every range is evaluated at the same archive
parameter. Missing and mixed results remain visible in the group. -/
namespace GeoLean.Validation.DatedControls

open GeoLean.General (SourceIndex)
open SharedBiasOriginals (Document)
open SharedSystematicConsistency (Band realBand)
open SharedBiasIntersection (intersect mem_intersect)

inductive GroupRow {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} (release : CheckedRelease study publication manifest) (parameter : ℚ) where
  | missing (control : Control) (permit : DatePermit release control) (absent : permit.entry.reading = none)
  | original (control : Control) (permit : DatePermit release control)
      {epochBytes basisBytes basisEvidence reference raw mechanismBytes evidence mechanismLimits archive locationBytes}
      {epoch : EpochCertificate selected.scope epochBytes limits}
      (basis : CheckedBasis selected.scope control selected.adoptedAt epoch basisBytes basisEvidence)
      (reading : VerifiedDate selected control basis.decoded.val reference raw limits)
      (present : permit.entry.reading = some reference)
      (mechanism : CheckedMechanism selected.scope control selected.adoptedAt mechanismBytes evidence mechanismLimits)
      (horizon : CheckedHorizon selected.scope control.location archive locationBytes)
      (supported : horizon.projected.parameterSupport.1 ≤ parameter ∧ parameter ≤ horizon.projected.parameterSupport.2)
      (mode : MaterialMode basis.decoded.val) (enrolled : mode ∈ reading.materialModes)

def GroupRow.control {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest} {parameter : ℚ} :
    GroupRow release parameter → Control
  | .missing control _ _ | .original control _ _ _ _ _ _ _ _ _ => control

def GroupRow.range {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest} {parameter : ℚ} :
    GroupRow release parameter → Option Band
  | .missing _ _ _ => none
  | .original _ _ _ _ _ mechanism horizon _ mode _ =>
    let choice : DepositionMode _ mechanism.decoded.val.basis := ⟨mode⟩
    choice.horizonBiasRange horizon.projected.coefficients parameter

def GroupRow.Supports {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest} {parameter : ℚ} :
    GroupRow release parameter → ℝ → Prop
  | .missing _ _ _, _ => False
  | .original _ _ _ _ _ mechanism horizon _ mode _, bias =>
    let choice : DepositionMode _ mechanism.decoded.val.basis := ⟨mode⟩
    choice.SupportsBias horizon.projected.coefficients parameter bias

theorem GroupRow.range_exact {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest} {parameter : ℚ}
    (row : GroupRow release parameter) {range : Band} (registered : row.range = some range) (bias : ℝ) :
    bias ∈ realBand range ↔ row.Supports bias := by
  cases row with
  | missing => cases registered
  | original _ _ _ _ _ mechanism horizon _ mode _ =>
    exact (DepositionMode.mk (mechanism := mechanism.decoded.val.basis) mode).horizonBiasRange_exact
      mechanism.valid horizon.projected.coefficients parameter bias registered

inductive GroupRowFailure
  | outsideArchive
  | unexpectedMode
  | missingMode
  | unregisteredMode
  deriving DecidableEq, Repr

def selectGroupRow {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest}
    {control : Control} (permit : DatePermit release control)
    {epochBytes basisBytes basisEvidence} {epoch : EpochCertificate selected.scope epochBytes limits}
    (basis : CheckedBasis selected.scope control selected.adoptedAt epoch basisBytes basisEvidence)
    {reference raw} (reading : DateReadout selected control basis.decoded.val limits reference raw)
    (released : permit.entry.reading = reference)
    {mechanismBytes evidence mechanismLimits archive locationBytes}
    (mechanism : CheckedMechanism selected.scope control selected.adoptedAt mechanismBytes evidence mechanismLimits)
    (horizon : CheckedHorizon selected.scope control.location archive locationBytes)
    (parameter : ℚ) (selection : Option (String × SourceIndex)) :
    Except GroupRowFailure (GroupRow release parameter) :=
  if supported : horizon.projected.parameterSupport.1 ≤ parameter ∧ parameter ≤ horizon.projected.parameterSupport.2 then
    match reading with
    | .missing =>
      match selection with
      | none => .ok (.missing control permit released)
      | some _ => .error .unexpectedMode
    | .original date =>
      match selection with
      | none => .error .missingMode
      | some identity =>
        match found : date.materialModes.find? (fun mode => decide (mode.reading.identity = identity)) with
        | none => .error .unregisteredMode
        | some mode =>
          .ok (.original control permit basis date released mechanism horizon supported mode
            (List.mem_of_find?_eq_some found))
  else .error .outsideArchive

def groupControls (study : Study) (group : SourceIndex) : List Control :=
  study.controls.filter (fun control => decide (control.systematicGroup = group))

structure CheckedGroup {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} (release : CheckedRelease study publication manifest) (parameter : ℚ)
    (group : SourceIndex) where
  rows : List (GroupRow release parameter)
  nonempty : rows ≠ []
  exact_roster : rows.map GroupRow.control = groupControls study.decoded.val group

inductive GroupFailure
  | absentGroup
  | rosterMismatch
  deriving DecidableEq, Repr

def checkGroup {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest} {parameter : ℚ}
    (group : SourceIndex) (rows : List (GroupRow release parameter)) :
    Except GroupFailure (CheckedGroup release parameter group) :=
  match rows with
  | [] => .error .absentGroup
  | first :: rest =>
    if exact : (first :: rest).map GroupRow.control = groupControls study.decoded.val group then
      .ok ⟨first :: rest, List.cons_ne_nil first rest, exact⟩
    else .error .rosterMismatch

def intersectRanges : List Band → Option Band
  | [] => none
  | first :: rest =>
    match intersectRanges rest with
    | none => some first
    | some remaining => some (intersect first remaining)

theorem intersectRanges_exact (ranges : List Band) (bias : ℝ) :
    (match intersectRanges ranges with
     | none => True
     | some compatible => bias ∈ realBand compatible) ↔
      ∀ range ∈ ranges, bias ∈ realBand range := by
  induction ranges with
  | nil => simp [intersectRanges]
  | cons first rest ih =>
    simp only [List.forall_mem_cons]
    cases exact : intersectRanges rest with
    | none =>
      rw [intersectRanges, exact, ← ih, exact]
      simp
    | some remaining =>
      rw [intersectRanges, exact, ← ih, exact]
      exact mem_intersect first remaining bias

def groupOverlap {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest} {parameter : ℚ}
    (rows : List (GroupRow release parameter)) : Option Band :=
  intersectRanges (rows.filterMap GroupRow.range)

theorem groupOverlap_exact
    {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest} {parameter : ℚ}
    (rows : List (GroupRow release parameter)) (bias : ℝ) :
    (match groupOverlap rows with
     | none => True
     | some compatible => bias ∈ realBand compatible) ↔
      ∀ row ∈ rows, (∃ range, row.range = some range) → row.Supports bias := by
  rw [groupOverlap, intersectRanges_exact]
  constructor
  · rintro admitted row enrolled ⟨range, exact⟩
    exact (row.range_exact exact bias).mp
      (admitted range (List.mem_filterMap.mpr ⟨row, enrolled, exact⟩))
  · intro admitted range enrolled
    obtain ⟨row, original, exact⟩ := List.mem_filterMap.mp enrolled
    exact (row.range_exact exact bias).mpr (admitted row original ⟨range, exact⟩)

def CheckedGroup.overlap {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest} {parameter : ℚ} {group : SourceIndex}
    (checked : CheckedGroup release parameter group) : Option Band :=
  groupOverlap checked.rows

theorem CheckedGroup.overlap_exact
    {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest} {parameter : ℚ} {group : SourceIndex}
    (checked : CheckedGroup release parameter group) (bias : ℝ) :
    (match checked.overlap with
     | none => True
     | some compatible => bias ∈ realBand compatible) ↔
      ∀ row ∈ checked.rows, (∃ range, row.range = some range) → row.Supports bias :=
  groupOverlap_exact checked.rows bias

inductive GroupDecision where
  | possible (range : Band)
  | adverse (range : Band)
  | incomplete (knownOverlap : Option Band)
  deriving DecidableEq, Repr

def decideGroupRows
    {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest} {parameter : ℚ}
    (rows : List (GroupRow release parameter)) : GroupDecision :=
  match groupOverlap rows with
  | none => .incomplete none
  | some range =>
    if range.2 < range.1 then .adverse range
    else if rows.all (fun row => row.range.isSome) then .possible range
    else .incomplete (some range)

theorem decideGroupRows_possible_at_lower
    {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest} {parameter : ℚ}
    (rows : List (GroupRow release parameter)) {range : Band}
    (result : decideGroupRows rows = .possible range) :
    (range.1 : ℝ) ∈ realBand range ∧ ∀ row ∈ rows, row.Supports (range.1 : ℝ) := by
  unfold decideGroupRows at result
  cases overlap : groupOverlap rows with
  | none => simp [overlap] at result
  | some common =>
    rw [overlap] at result
    dsimp only at result
    split at result
    · contradiction
    · rename_i ordered
      split at result
      · rename_i complete
        have same := GroupDecision.possible.inj result
        subst range
        have band : (common.1 : ℝ) ∈ realBand common :=
          ⟨le_rfl, by exact_mod_cast le_of_not_gt ordered⟩
        refine ⟨band, fun row enrolled => ?_⟩
        have supports := groupOverlap_exact rows (common.1 : ℝ)
        rw [overlap] at supports
        exact supports.mp band row enrolled (Option.isSome_iff_exists.mp (List.all_eq_true.mp complete row enrolled))
      · contradiction

def CheckedGroup.decision
    {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest} {parameter : ℚ} {group : SourceIndex}
    (checked : CheckedGroup release parameter group) : GroupDecision :=
  decideGroupRows checked.rows

theorem CheckedGroup.possible_at_lower
    {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest} {parameter : ℚ} {group : SourceIndex}
    (checked : CheckedGroup release parameter group) {range : Band}
    (result : checked.decision = .possible range) :
    (range.1 : ℝ) ∈ realBand range ∧ ∀ row ∈ checked.rows, row.Supports (range.1 : ℝ) :=
  decideGroupRows_possible_at_lower checked.rows result

theorem CheckedGroup.possible_sound
    {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest} {parameter : ℚ} {group : SourceIndex}
    (checked : CheckedGroup release parameter group) {range : Band}
    (result : checked.decision = .possible range) :
    ∃ bias ∈ realBand range, ∀ row ∈ checked.rows, row.Supports bias :=
  ⟨range.1, checked.possible_at_lower result⟩

theorem decideGroupRows_adverse
    {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest} {parameter : ℚ}
    (rows : List (GroupRow release parameter)) {range : Band}
    (result : decideGroupRows rows = .adverse range) :
    ¬ ∃ bias, ∀ row ∈ rows, row.Supports bias := by
  unfold decideGroupRows at result
  cases overlap : groupOverlap rows with
  | none => simp [overlap] at result
  | some common =>
    rw [overlap] at result
    dsimp only at result
    split at result
    · rename_i empty
      rintro ⟨bias, all⟩
      have supports := groupOverlap_exact rows bias
      rw [overlap] at supports
      have inside := supports.mpr fun row enrolled _ => all row enrolled
      exact (not_le.mpr empty) (by exact_mod_cast inside.1.trans inside.2)
    · split at result <;> contradiction

theorem CheckedGroup.adverse_sound
    {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest} {parameter : ℚ} {group : SourceIndex}
    (checked : CheckedGroup release parameter group) {range : Band}
    (result : checked.decision = .adverse range) :
    ¬ ∃ bias, ∀ row ∈ checked.rows, row.Supports bias :=
  decideGroupRows_adverse checked.rows result

#print axioms GroupRow.range_exact
#print axioms intersectRanges_exact
#print axioms CheckedGroup.overlap_exact
#print axioms CheckedGroup.possible_sound
#print axioms CheckedGroup.adverse_sound

end GeoLean.Validation.DatedControls

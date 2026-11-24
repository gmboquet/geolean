import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.List.Nodup

/-! Exact interval arithmetic for the paired fit-only OneStrata R02 comparison.
The producer's conditional loss bounds and completeness of the externally
selected finite fit roster are premises. Every paired margin uses a single
history, calibration cell, and calibration/deposition coordinate. -/
namespace GeoLean.OneStrata.R02.ReworkingDecision

structure Band where
  lower : ℚ
  upper : ℚ
  deriving DecidableEq, Repr

def Band.Valid (band : Band) : Prop :=
  0 ≤ band.lower ∧ band.lower ≤ band.upper ∧ band.upper ≤ 1

instance (band : Band) : Decidable band.Valid := by
  unfold Band.Valid
  infer_instance

def Band.Contains (band : Band) (value : ℚ) : Prop :=
  band.lower ≤ value ∧ value ≤ band.upper

structure Point where
  history : String
  calibrationCell : Nat
  calibration : ℚ
  deposition : ℚ
  deriving DecidableEq, Repr

structure Loss where
  point : Point
  band : Band
  deriving DecidableEq, Repr

structure PairedLoss where
  point : Point
  candidate : Loss
  reference : Loss
  deriving DecidableEq, Repr

def PairedLoss.Valid (row : PairedLoss) : Prop :=
  row.candidate.point = row.point ∧ row.reference.point = row.point ∧
    row.candidate.band.Valid ∧ row.reference.band.Valid

instance (row : PairedLoss) : Decidable row.Valid := by
  unfold PairedLoss.Valid
  infer_instance

structure Criteria where
  maximumLoss : ℚ
  minimumImprovement : ℚ
  deriving DecidableEq, Repr

def Criteria.Valid (criteria : Criteria) : Prop :=
  0 ≤ criteria.maximumLoss ∧ 0 ≤ criteria.minimumImprovement ∧ criteria.minimumImprovement ≤ 1

instance (criteria : Criteria) : Decidable criteria.Valid := by
  unfold Criteria.Valid
  infer_instance

structure ScoredPoint where
  point : Point
  candidate : Band
  reference : Band
  margin : Band
  deriving DecidableEq, Repr

def margin (improvement : ℚ) (candidate reference : Band) : Band :=
  ⟨candidate.lower - (1 - improvement) * reference.upper,
    candidate.upper - (1 - improvement) * reference.lower⟩

/-- The paired band encloses the signed relative margin at the same point. -/
theorem margin_sound {improvement : ℚ} {candidate reference : Band} {left right : ℚ}
    (adopted : improvement ≤ 1) (candidateSound : candidate.Contains left)
    (referenceSound : reference.Contains right) :
    (margin improvement candidate reference).Contains (left - (1 - improvement) * right) := by
  have factor := sub_nonneg.mpr adopted
  exact ⟨sub_le_sub candidateSound.1 (mul_le_mul_of_nonneg_left referenceSound.2 factor),
    sub_le_sub candidateSound.2 (mul_le_mul_of_nonneg_left referenceSound.1 factor)⟩

def PairedLoss.score (row : PairedLoss) (criteria : Criteria) : ScoredPoint :=
  ⟨row.point, row.candidate.band, row.reference.band,
    margin criteria.minimumImprovement row.candidate.band row.reference.band⟩

def hull : List Band → Option Band
  | [] => none
  | first :: rest =>
    some (match hull rest with
      | none => first
      | some other => ⟨min first.lower other.lower, max first.upper other.upper⟩)

/-- The global hull retains any value enclosed at a selected point. -/
theorem hull_contains {bands : List Band} {whole item : Band} {value : ℚ}
    (observed : hull bands = some whole) (selected : item ∈ bands)
    (inside : item.Contains value) : whole.Contains value := by
  induction bands generalizing whole with
  | nil => cases selected
  | cons first rest ih =>
    simp only [hull] at observed
    cases later : hull rest with
    | none =>
      have empty : rest = [] := by
        cases rest with
        | nil => rfl
        | cons next tail => simp [hull] at later
      subst rest
      simp [hull] at observed selected
      subst whole
      subst item
      exact inside
    | some other =>
      have wholeShape : (⟨min first.lower other.lower, max first.upper other.upper⟩ : Band) = whole := by
        simpa only [later, Option.some.injEq] using observed
      rw [← wholeShape]
      rcases List.mem_cons.mp selected with atFirst | retained
      · subst item
        exact ⟨(min_le_left _ _).trans inside.1, inside.2.trans (le_max_left _ _)⟩
      · have earlier := ih later retained
        exact ⟨(min_le_right _ _).trans earlier.1, earlier.2.trans (le_max_right _ _)⟩

structure Summary where
  candidate : Band
  reference : Band
  margin : Band
  deriving DecidableEq, Repr

def summarize (points : List ScoredPoint) : Option Summary := do
  let candidate ← hull (points.map ScoredPoint.candidate)
  let reference ← hull (points.map ScoredPoint.reference)
  let margin ← hull (points.map ScoredPoint.margin)
  return ⟨candidate, reference, margin⟩

inductive Decision where
  | within | outside | unresolved
  deriving DecidableEq, Repr

def maximumDecision (maximum : ℚ) (candidate : Band) : Decision :=
  if candidate.upper ≤ maximum then .within
  else if maximum < candidate.lower then .outside else .unresolved

def relativeDecision (summary : Summary) : Decision :=
  if 0 < summary.margin.lower then .outside
  else if 0 < summary.reference.lower ∧ summary.margin.upper ≤ 0 then .within
  else .unresolved

theorem favorable_relative_guard {summary : Summary} (within : relativeDecision summary = .within) :
    0 < summary.reference.lower ∧ summary.margin.upper ≤ 0 := by
  unfold relativeDecision at within
  split at within
  · contradiction
  · split at within
    · assumption
    · contradiction

def combine (maximum relative : Decision) : Decision :=
  if maximum = .outside ∨ relative = .outside then .outside
  else if maximum = .within ∧ relative = .within then .within else .unresolved

structure Report where
  points : List ScoredPoint
  summary : Option Summary
  maximum : Decision
  relative : Decision
  overall : Decision
  deriving DecidableEq, Repr

/-- Form every margin before constructing the global hull. The retained
reference and candidate hulls are reported independently for audit. -/
def compare (criteria : Criteria) (selected : List Point) (rows : List PairedLoss) : Option Report :=
  if criteria.Valid ∧ selected.Nodup ∧ rows.map PairedLoss.point = selected ∧
      rows.all (fun row => decide row.Valid) = true then
    let points := rows.map (fun row => row.score criteria)
    let summary := summarize points
    let maximum := (summary.map (fun value => maximumDecision criteria.maximumLoss value.candidate)).getD .unresolved
    let relative := (summary.map relativeDecision).getD .unresolved
    some ⟨points, summary, maximum, relative, combine maximum relative⟩
  else none

/-- A returned report retains every original finite fit witness, with the
candidate and reference bound to that witness before margin aggregation. -/
theorem checkedFitOnlyLoss {criteria : Criteria} {selected : List Point} {rows : List PairedLoss}
    {report : Report} (accepted : compare criteria selected rows = some report) :
    criteria.Valid ∧ selected.Nodup ∧ rows.map PairedLoss.point = selected ∧
      (∀ row ∈ rows, row.Valid) ∧ report.points = rows.map (fun row => row.score criteria) := by
  unfold compare at accepted
  split at accepted
  · rename_i checked
    obtain ⟨criteriaValid, distinct, roster, valid⟩ := checked
    have rowsValid : ∀ row ∈ rows, row.Valid := by
      simpa only [List.all_eq_true, decide_eq_true_eq] using valid
    exact ⟨criteriaValid, distinct, roster, rowsValid, (congrArg Report.points (Option.some.inj accepted)).symm⟩
  · contradiction

end GeoLean.OneStrata.R02.ReworkingDecision

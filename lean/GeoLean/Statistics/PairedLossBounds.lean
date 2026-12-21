import Mathlib.Algebra.Order.Ring.Rat

/-! Rational enclosures for paired losses. Compute the signed relative
margin on each pair before taking the hull over possible cases. -/
namespace GeoLean.Statistics.PairedLossBounds

structure Band where
  lower : ℚ
  upper : ℚ
  deriving DecidableEq, Repr

def Band.Contains (band : Band) (value : ℚ) : Prop :=
  band.lower ≤ value ∧ value ≤ band.upper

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

end GeoLean.Statistics.PairedLossBounds

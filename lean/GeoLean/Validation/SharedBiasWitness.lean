import GeoLean.General.ScientificTypes
import GeoLean.Validation.SharedBiasIntersection

/-! Retain the calibration or reading originals that impose the decisive
bounds of a shared systematic error. Earlier sources win exact ties. -/
namespace GeoLean.Validation.SharedBiasWitness

open GeoLean.General (SourceIndex)
open SharedSystematicConsistency
open SharedBiasIntersection (commonBias intersect)
open Set

structure Constraint where
  source : SourceIndex
  band : Band
  deriving DecidableEq

structure Extremes where
  lower : Constraint
  upper : Constraint
  deriving DecidableEq

def Extremes.band (result : Extremes) : Band :=
  (result.lower.band.1, result.upper.band.2)

def Extremes.add (result : Extremes) (row : Constraint) : Extremes :=
  ⟨if result.lower.band.1 < row.band.1 then row else result.lower,
    if row.band.2 < result.upper.band.2 then row else result.upper⟩

theorem Extremes.add_band (result : Extremes) (row : Constraint) :
    (result.add row).band = intersect result.band row.band := by
  apply Prod.ext
  · by_cases lower : result.lower.band.1 < row.band.1
    · simp [Extremes.add, Extremes.band, intersect, lower, max_eq_right lower.le]
    · simp [Extremes.add, Extremes.band, intersect, lower, max_eq_left (le_of_not_gt lower)]
  · by_cases upper : row.band.2 < result.upper.band.2
    · simp [Extremes.add, Extremes.band, intersect, upper, min_eq_right upper.le]
    · simp [Extremes.add, Extremes.band, intersect, upper, min_eq_left (le_of_not_gt upper)]

private theorem Extremes.add_sources (result : Extremes) (row : Constraint) :
    ((result.add row).lower = result.lower ∨ (result.add row).lower = row) ∧
      ((result.add row).upper = result.upper ∨ (result.add row).upper = row) := by
  constructor <;> simp only [Extremes.add] <;> split <;> simp

def labeled (item : SourceIndex × Reading) : Constraint :=
  ⟨item.1, item.2.permitted⟩

def selected (calibration : Constraint) (readings : List (SourceIndex × Reading)) : Extremes :=
  (readings.map labeled).foldl Extremes.add ⟨calibration, calibration⟩

private theorem folded_band (state : Extremes) (readings : List (SourceIndex × Reading)) :
    ((readings.map labeled).foldl Extremes.add state).band =
      commonBias state.band (readings.map Prod.snd) := by
  induction readings generalizing state with
  | nil => rfl
  | cons row rest ih =>
    simp only [List.map_cons, List.foldl_cons, commonBias]
    rw [ih, Extremes.add_band]
    rfl

theorem selected_band (calibration : Constraint) (readings : List (SourceIndex × Reading)) :
    (selected calibration readings).band = commonBias calibration.band (readings.map Prod.snd) := by
  exact folded_band ⟨calibration, calibration⟩ readings

private theorem retain_source {selected updated previous added : Constraint} {rest : List Constraint}
    (current : selected ∈ updated :: rest) (origin : updated = previous ∨ updated = added) :
    selected ∈ previous :: added :: rest := by
  rcases List.mem_cons.mp current with changed | still
  · rcases origin with prior | new
    · exact List.mem_cons.mpr (Or.inl (changed.trans prior))
    · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl (changed.trans new))))
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ still)

private theorem folded_origins (state : Extremes) (rows : List Constraint) :
    (rows.foldl Extremes.add state).lower ∈ state.lower :: rows ∧
      (rows.foldl Extremes.add state).upper ∈ state.upper :: rows := by
  induction rows generalizing state with
  | nil => simp
  | cons row rest ih =>
    simp only [List.foldl_cons]
    obtain ⟨lower, upper⟩ := ih (state.add row)
    obtain ⟨lowerOrigin, upperOrigin⟩ := state.add_sources row
    exact ⟨retain_source lower lowerOrigin, retain_source upper upperOrigin⟩

theorem selected_originals (calibration : Constraint) (readings : List (SourceIndex × Reading)) :
    (selected calibration readings).lower ∈ calibration :: readings.map labeled ∧
      (selected calibration readings).upper ∈ calibration :: readings.map labeled :=
  folded_origins ⟨calibration, calibration⟩ _

/-- The two original extremal sources alone exclude any shared bias when
the selected upper lies strictly below the selected lower. -/
theorem conflicting_pair (result : Extremes) (strict : result.band.2 < result.band.1) :
    ¬∃ bias ∈ realBand result.lower.band, bias ∈ realBand result.upper.band := by
  rintro ⟨bias, lower, upper⟩
  have conflict : (result.upper.band.2 : ℝ) < (result.lower.band.1 : ℝ) := by
    exact_mod_cast strict
  exact (not_le_of_gt conflict) (lower.1.trans upper.2)

#print axioms selected_band
#print axioms selected_originals
#print axioms conflicting_pair

end GeoLean.Validation.SharedBiasWitness

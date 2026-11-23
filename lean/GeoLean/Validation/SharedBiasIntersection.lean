import GeoLean.Validation.SharedSystematicConsistency

/-! A required world uses one shared systematic bias for every original
reading in the adopted calibration group. -/
namespace GeoLean.Validation.SharedBiasIntersection

open SharedSystematicConsistency
open Set

def intersect (left right : Band) : Band :=
  (max left.1 right.1, min left.2 right.2)

theorem mem_intersect (left right : Band) (bias : ℝ) :
    bias ∈ realBand (intersect left right) ↔ bias ∈ realBand left ∧ bias ∈ realBand right := by
  simp only [intersect, realBand, mem_Icc, Rat.cast_max, Rat.cast_min, max_le_iff, le_min_iff]
  tauto

def commonBias (calibration : Band) : List Reading → Band
  | [] => calibration
  | reading :: rest => commonBias (intersect calibration reading.permitted) rest

theorem commonBias_iff (calibration : Band) (readings : List Reading) (bias : ℝ)
    (valid : ∀ reading ∈ readings, reading.Valid) :
    bias ∈ realBand (commonBias calibration readings) ↔
      bias ∈ realBand calibration ∧ ∀ reading ∈ readings, reading.Supports bias := by
  induction readings generalizing calibration with
  | nil => simp [commonBias]
  | cons reading rest ih =>
    have headValid := valid reading List.mem_cons_self
    have restValid : ∀ row ∈ rest, row.Valid :=
      fun row enrolled => valid row (List.mem_cons_of_mem _ enrolled)
    rw [commonBias, ih _ restValid, mem_intersect, reading.permitted_iff headValid]
    simp only [List.forall_mem_cons, and_assoc]

theorem feasible_iff (calibration : Band) (readings : List Reading)
    (valid : ∀ reading ∈ readings, reading.Valid) :
    (∃ bias ∈ realBand calibration, ∀ reading ∈ readings, reading.Supports bias) ↔
      (commonBias calibration readings).1 ≤ (commonBias calibration readings).2 := by
  constructor
  · rintro ⟨bias, adopted, all⟩
    have h := (commonBias_iff calibration readings bias valid).mpr ⟨adopted, all⟩
    exact_mod_cast h.1.trans h.2
  · intro ordered
    let bias : ℝ := (commonBias calibration readings).1
    have h : bias ∈ realBand (commonBias calibration readings) :=
      ⟨le_rfl, by
        change ((commonBias calibration readings).1 : ℝ) ≤ ((commonBias calibration readings).2 : ℝ)
        exact_mod_cast ordered⟩
    obtain ⟨adopted, all⟩ := (commonBias_iff calibration readings bias valid).mp h
    exact ⟨bias, adopted, all⟩

theorem contradiction_iff (calibration : Band) (readings : List Reading)
    (valid : ∀ reading ∈ readings, reading.Valid) :
    (¬∃ bias ∈ realBand calibration, ∀ reading ∈ readings, reading.Supports bias) ↔
      (commonBias calibration readings).2 < (commonBias calibration readings).1 := by
  rw [feasible_iff calibration readings valid, not_le]

#print axioms mem_intersect
#print axioms commonBias_iff
#print axioms feasible_iff
#print axioms contradiction_iff

end GeoLean.Validation.SharedBiasIntersection

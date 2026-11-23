import GeoLean.Validation.AssemblageCalibrationInterval

/-! Allocate the registered family risk to both sides of each exact
calibration event in the adopted original assay. -/
namespace GeoLean.Validation.AssemblageObservation

open GeoLean.General.AssemblageLikelihoodSource (Assay Assemblage TaphonomicPath)

structure AssayCalibrationEvent where
  response : Assemblage
  paths : List TaphonomicPath
  deriving DecidableEq

def calibrationEventRoster (assay : Assay) : List AssayCalibrationEvent :=
  assay.assemblages.flatMap fun response =>
    (calibrationEvents assay.taxa response).map (fun paths => ⟨response, paths⟩)

theorem calibrationEventRoster_exact (assay : Assay) (event : AssayCalibrationEvent) :
    event ∈ calibrationEventRoster assay ↔
      event.response ∈ assay.assemblages ∧ event.paths ∈ calibrationEvents assay.taxa event.response := by
  constructor
  · intro included
    obtain ⟨response, inAssay, selected⟩ := List.mem_flatMap.mp included
    obtain ⟨paths, inEvents, rfl⟩ := List.mem_map.mp selected
    exact ⟨inAssay, inEvents⟩
  · rintro ⟨inAssay, inEvents⟩
    exact List.mem_flatMap.mpr ⟨event.response, inAssay, List.mem_map.mpr ⟨event.paths, inEvents, rfl⟩⟩

def calibrationPerBoundRisk (familyRisk : ℚ) (events : ℕ) : ℚ :=
  familyRisk / (max 1 (2 * events) : ℕ)

theorem calibrationPerBoundRisk_valid {familyRisk : ℚ} (events : ℕ)
    (positive : 0 < familyRisk) (belowOne : familyRisk < 1) :
    0 < calibrationPerBoundRisk familyRisk events ∧ calibrationPerBoundRisk familyRisk events < 1 := by
  have atLeastOne : (1 : ℚ) ≤ (max 1 (2 * events) : ℕ) := by
    exact_mod_cast le_max_left 1 (2 * events)
  exact ⟨div_pos positive (zero_lt_one.trans_le atLeastOne),
    (div_le_self positive.le atLeastOne).trans_lt belowOne⟩

theorem calibrationPerBoundRisk_budget {familyRisk : ℚ} (events : ℕ) (nonnegative : 0 ≤ familyRisk) :
    ((2 * events : ℕ) : ℚ) * calibrationPerBoundRisk familyRisk events ≤ familyRisk := by
  let bounds := 2 * events
  let divisor := max 1 bounds
  have ordered : (bounds : ℚ) ≤ (divisor : ℚ) := by exact_mod_cast le_max_right 1 bounds
  have positive : 0 < (divisor : ℚ) := by
    exact_mod_cast (zero_lt_one.trans_le (le_max_left 1 bounds) : 0 < divisor)
  change (bounds : ℚ) * (familyRisk / divisor) ≤ familyRisk
  calc
    _ ≤ (divisor : ℚ) * (familyRisk / divisor) :=
      mul_le_mul_of_nonneg_right ordered (div_nonneg nonnegative positive.le)
    _ = _ := by field_simp

theorem calibrationPerBoundRisk_exact (familyRisk : ℚ) {events : ℕ} (nonempty : 0 < events) :
    ((2 * events : ℕ) : ℚ) * calibrationPerBoundRisk familyRisk events = familyRisk := by
  have enough : 1 ≤ 2 * events := by omega
  have positive : 0 < ((2 * events : ℕ) : ℚ) := by positivity
  rw [calibrationPerBoundRisk, max_eq_right enough]
  field_simp

#print axioms calibrationEventRoster_exact
#print axioms calibrationPerBoundRisk_valid
#print axioms calibrationPerBoundRisk_budget
#print axioms calibrationPerBoundRisk_exact

end GeoLean.Validation.AssemblageObservation

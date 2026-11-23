import GeoLean.Validation.AssemblageReferencePathSupport
import Mathlib.Data.List.Dedup
import Mathlib.Algebra.Order.BigOperators.Group.List

/-! Calibration events are fixed by the original assay before reference
measurements are examined. Each event retains the original path order. -/
namespace GeoLean.Validation.AssemblageObservation

open GeoLean.General.AssemblageLikelihoodSource (Assemblage Call TaphonomicPath)

inductive CalibrationSelector
  | singleton (key : ℕ × ℕ × List Call)
  | preserved (mask : ℕ)
  | recovered (mask : ℕ)
  | classified (calls : List Call)
  | taxonPreserved (index : ℕ)
  | taxonRecovered (index : ℕ)
  | taxonCall (index : ℕ) (call : Call)

def CalibrationSelector.matches (selector : CalibrationSelector) (path : TaphonomicPath) : Bool :=
  match selector with
  | .singleton key => decide (path.identity = key)
  | .preserved mask => path.preserved == mask
  | .recovered mask => path.recovered == mask
  | .classified calls => decide (path.calls = calls)
  | .taxonPreserved index => path.preserved.testBit index
  | .taxonRecovered index => path.recovered.testBit index
  | .taxonCall index call => decide (path.calls[index]? = some call)

def calibrationSelectors (taxa : List String) (response : Assemblage) : List CalibrationSelector :=
  response.paths.flatMap (fun path =>
    [.singleton path.identity, .preserved path.preserved, .recovered path.recovered, .classified path.calls]) ++
    (List.range taxa.length).flatMap (fun index =>
      [.taxonPreserved index, .taxonRecovered index, .taxonCall index .positive,
        .taxonCall index .negative, .taxonCall index .unreported])

def CalibrationSelector.paths (selector : CalibrationSelector) (response : Assemblage) : List TaphonomicPath :=
  response.paths.filter selector.matches

def calibrationEvents (taxa : List String) (response : Assemblage) : List (List TaphonomicPath) :=
  (((calibrationSelectors taxa response).map (fun selector => selector.paths response)).filter
    (fun event => decide (event ≠ [] ∧ event ≠ response.paths))).dedup

theorem calibrationEvents_exact (taxa : List String) (response : Assemblage) (event : List TaphonomicPath) :
    event ∈ calibrationEvents taxa response ↔ event ≠ [] ∧ event ≠ response.paths ∧
      ∃ selector ∈ calibrationSelectors taxa response, selector.paths response = event := by
  simp only [calibrationEvents, List.mem_dedup, List.mem_filter, List.mem_map, decide_eq_true_eq]
  tauto

theorem calibrationEvents_unique (taxa : List String) (response : Assemblage) :
    (calibrationEvents taxa response).Nodup :=
  List.nodup_dedup _

def eventWeight (upper : Bool) (path : TaphonomicPath) : ℚ :=
  if upper then path.upper else path.lower

def eventEndmembers (event : List TaphonomicPath) : ℚ × ℚ :=
  ((event.map (eventWeight false)).sum, (event.map (eventWeight true)).sum)

private theorem eventWeight_total {response : Assemblage} (admitted : AdmittedAssemblage response) (upper : Bool) :
    (response.paths.map (eventWeight upper)).sum = 1 := by
  cases upper
  · simpa only [eventWeight, Bool.false_eq_true, if_false, TaphonomicPath.probability, mul_zero, add_zero]
      using admitted.probability_total 0
  · have asUpper (path : TaphonomicPath) : path.probability 1 = path.upper := by
      unfold TaphonomicPath.probability
      ring
    simpa only [eventWeight, if_true, asUpper] using admitted.probability_total 1

theorem calibrationEvent_weight_bounds {taxa response event}
    (admitted : AdmittedAssemblage response) (selected : event ∈ calibrationEvents taxa response) (upper : Bool) :
    0 ≤ (event.map (eventWeight upper)).sum ∧ (event.map (eventWeight upper)).sum ≤ 1 := by
  obtain ⟨_, _, selector, _, rfl⟩ := (calibrationEvents_exact taxa response event).mp selected
  have sublist : List.Sublist (selector.paths response) response.paths := List.filter_sublist
  have nonnegative : ∀ value ∈ response.paths.map (eventWeight upper), 0 ≤ value := by
    intro value present
    obtain ⟨path, enrolled, rfl⟩ := List.mem_map.mp present
    have supported := admitted.paths path enrolled
    cases upper
    · exact supported.lower.1
    · exact supported.upper.1
  refine ⟨?_, ?_⟩
  · have minimum : List.Sublist ([] : List ℚ) ((selector.paths response).map (eventWeight upper)) :=
      List.nil_sublist _
    simpa only [List.sum_nil] using
      minimum.sum_le_sum (fun value present => nonnegative value ((sublist.map _).subset present))
  · exact ((sublist.map _).sum_le_sum nonnegative).trans_eq (eventWeight_total admitted upper)

#print axioms calibrationEvents_exact
#print axioms calibrationEvents_unique
#print axioms calibrationEvent_weight_bounds

end GeoLean.Validation.AssemblageObservation

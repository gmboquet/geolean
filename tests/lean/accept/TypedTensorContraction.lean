import GeoLean.General.ScientificTypes

namespace GeoLean.TypedTensorContractionFixture
open GeoLean.General

private def source : SourceIndex := ⟨"tensor-declaration", 0⟩

private def tensor : TensorType where
  source := source
  rows := 2
  columns := 2
  unit := {length := 1, time := -1}
  rowFrame := "output-frame"
  columnFrame := "input-frame"
  rowDomain := "output-domain"
  columnDomain := "input-domain"
  rows_positive := by decide
  columns_positive := by decide

private def vector : VectorType where
  source := ⟨"vector-declaration", 0⟩
  length := 2
  unit := {time := 1}
  frame := "input-frame"
  domain := "input-domain"
  length_positive := by decide

private def expected : VectorType where
  source := source
  length := 2
  unit := {length := 1}
  frame := "output-frame"
  domain := "output-domain"
  length_positive := by decide

private def matrix : tensor.Carrier := ![![1, 2], ![3, 4]]
private def components : vector.Carrier := ![5, 7]

private def contracted : Fin 2 → ℚ := tensor.contractValue vector rfl rfl rfl matrix components

theorem original_vector_check_retains_indices_and_carrier :
    VectorType.check ⟨"vector-declaration", 0⟩ 2 {time := 1} "input-frame" "input-domain" =
      some vector ∧ vector.Carrier = (Fin 2 → ℚ) := by
  constructor
  · decide +kernel
  · rfl

theorem zero_original_vector_extent_refused :
    (VectorType.check ⟨"vector-declaration", 0⟩ 0 {time := 1} "input-frame" "input-domain").isNone = true := by
  decide +kernel

theorem contraction_selects_exact_type : tensor.contract? vector = some expected := by
  decide +kernel

theorem contraction_values_are_exact : contracted 0 = 19 ∧ contracted 1 = 43 := by
  decide +kernel

theorem changed_frame_refused :
    (tensor.contract? {vector with frame := "other-frame"}).isNone = true := by
  decide +kernel

theorem changed_domain_refused :
    (tensor.contract? {vector with domain := "other-domain"}).isNone = true := by
  decide +kernel

theorem changed_extent_refused :
    (tensor.contract? {vector with length := 3, length_positive := by decide}).isNone = true := by
  decide +kernel

#print axioms original_vector_check_retains_indices_and_carrier
#print axioms zero_original_vector_extent_refused
#print axioms contraction_selects_exact_type
#print axioms contraction_values_are_exact
#print axioms changed_frame_refused
#print axioms changed_domain_refused
#print axioms changed_extent_refused

end GeoLean.TypedTensorContractionFixture

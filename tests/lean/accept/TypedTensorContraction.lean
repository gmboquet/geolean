import GeoLean.General.SourceCorrespondence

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

private def shear : DifferenceTransform 2 where
  matrix := ![![1, 1], ![0, 1]]
  inverse := ![![1, -1], ![0, 1]]
  left_inverse := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  right_inverse := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel

theorem shear_preserves_exact_rational_coordinates :
    shear.apply ![2, 3] = ![5, 3] ∧ shear.reverse.apply ![5, 3] = ![2, 3] := by
  constructor
  · ext i
    fin_cases i <;> decide +kernel
  · ext i
    fin_cases i <;> decide +kernel

theorem shear_round_trips_on_original_values :
    shear.reverse.apply (shear.apply ![2, 3]) = ![2, 3] ∧
      shear.apply (shear.reverse.apply ![5, 3]) = ![5, 3] :=
  ⟨shear.reverse_apply_apply _, shear.apply_reverse_apply _⟩

private def nonsquareTensor : TensorType := {tensor with columns := 3, columns_positive := by decide}

theorem original_nonsquare_tensor_check_and_carrier :
    TensorType.check source 2 3 tensor.unit tensor.rowFrame tensor.columnFrame tensor.rowDomain tensor.columnDomain =
      some nonsquareTensor ∧ nonsquareTensor.Carrier = (Fin 2 → Fin 3 → ℚ) := by
  constructor
  · decide +kernel
  · rfl

theorem original_nonsquare_tensor_exact_coordinates :
    nonsquareTensor.apply ![![1, 0, 2], ![0, 3, 1]] ![2, 3, 4] = ![10, 13] := by
  ext i
  fin_cases i <;> decide +kernel

theorem zero_tensor_rows_refused :
    (TensorType.check source 0 3 tensor.unit tensor.rowFrame tensor.columnFrame
      tensor.rowDomain tensor.columnDomain).isNone = true := by
  decide +kernel

theorem zero_tensor_columns_refused :
    (TensorType.check source 2 0 tensor.unit tensor.rowFrame tensor.columnFrame
      tensor.rowDomain tensor.columnDomain).isNone = true := by
  decide +kernel

private def originalFrame := "sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
private def originalDomain := "sha256:bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"
private def originalWireSource : SourceIndex := ⟨"original-vector-type-document", 173⟩

private def vectorWire (frame : String) (axes : List Int) : GeoLean.Wire.Value :=
  .object [("domain", .string originalDomain), ("frame", .string frame), ("length", .integer 2),
    ("tag", .string "vector"), ("unit", .array (axes.map GeoLean.Wire.Value.integer))]

private def originalAxes : List Int := [0, 0, 1, 0, 0, 0, 0]

theorem original_wire_vector_indices_retained :
    VectorType.decodeOriginal originalWireSource (vectorWire originalFrame originalAxes) =
      some {vector with source := originalWireSource, frame := originalFrame, domain := originalDomain} := by
  decide +kernel

theorem malformed_original_wire_frame_refused :
    (VectorType.decodeOriginal originalWireSource (vectorWire "foreign-frame" originalAxes)).isNone = true := by
  decide +kernel

theorem malformed_original_wire_dimension_refused :
    (VectorType.decodeOriginal originalWireSource (vectorWire originalFrame [0, 0, 1, 0, 0, 0])).isNone = true := by
  decide +kernel

private def originalVectorBytes : List UInt8 :=
  (r#"{"domain":""# ++ originalDomain ++ r#"","frame":""# ++ originalFrame ++
    r#"","length":2,"tag":"vector","unit":[0,0,1,0,0,0,0]}"#).toUTF8.data.toList

private def measuredWireSource : SourceIndex := {originalWireSource with bytes := originalVectorBytes.length}
private def vectorLimits : GeoLean.Wire.Limits := {bytes := 512, depth := 8, nodes := 32}

theorem original_vector_bytes_retain_exact_source_and_indices :
    VectorType.decodeOriginalBytes measuredWireSource originalVectorBytes vectorLimits =
      some {vector with source := measuredWireSource, frame := originalFrame, domain := originalDomain} := by
  decide +kernel

theorem wrong_original_vector_byte_count_refused :
    (VectorType.decodeOriginalBytes {measuredWireSource with bytes := measuredWireSource.bytes + 1}
      originalVectorBytes vectorLimits).isNone = true := by
  decide +kernel

theorem too_small_original_vector_byte_limit_refused :
    (VectorType.decodeOriginalBytes measuredWireSource originalVectorBytes
      {vectorLimits with bytes := originalVectorBytes.length - 1}).isNone = true := by
  decide +kernel

private def versionedVector (length : Int) (frame : String) : GeoLean.Wire.Value :=
  .object [
    ("format", .string "scicert-scientific-types/0.1"),
    ("id", .string "vector-original"),
    ("kind", .string "vector"),
    ("payload", .object [
      ("length", .integer length), ("frame", .string frame),
      ("domain", .string "input-domain"), ("unit", .array (originalAxes.map GeoLean.Wire.Value.integer))
    ])
  ]

theorem versioned_vector_keeps_exact_named_references :
    VectorType.decodeDeclaration vector.source (versionedVector 2 "input-frame") = some vector := by
  decide +kernel

theorem versioned_zero_vector_extent_refused :
    (VectorType.decodeDeclaration vector.source (versionedVector 0 "input-frame")).isNone = true := by
  decide +kernel

theorem versioned_invalid_vector_reference_refused :
    (VectorType.decodeDeclaration vector.source (versionedVector 2 "foreign frame")).isNone = true := by
  decide +kernel

private def versionedTensor (rowFrame columnFrame : String) : GeoLean.Wire.Value :=
  .object [
    ("format", .string "scicert-scientific-types/0.1"),
    ("id", .string "tensor-original"),
    ("kind", .string "tensor"),
    ("payload", .object [
      ("rows", .integer 2), ("columns", .integer 3),
      ("unit", .array ((GeoLean.Scientific.Dimensions.integerWire tensor.unit).map GeoLean.Wire.Value.integer)),
      ("row_frame", .string rowFrame), ("column_frame", .string columnFrame),
      ("row_domain", .string tensor.rowDomain), ("column_domain", .string tensor.columnDomain)
    ])
  ]

theorem versioned_tensor_keeps_exact_independent_indices :
    TensorType.decodeDeclaration source (versionedTensor tensor.rowFrame tensor.columnFrame) =
      some nonsquareTensor := by
  decide +kernel

theorem versioned_tensor_invalid_row_reference_refused :
    (TensorType.decodeDeclaration source (versionedTensor "foreign row" tensor.columnFrame)).isNone = true := by
  decide +kernel

theorem versioned_tensor_invalid_column_reference_refused :
    (TensorType.decodeDeclaration source (versionedTensor tensor.rowFrame "foreign column")).isNone = true := by
  decide +kernel

private def namedVectorBytes : List UInt8 :=
  (r#"
{"format":"scicert-scientific-types/0.1","id":"vector-original","kind":"vector",
 "payload":{"length":3,"unit":[0,0,1,0,0,0,0],"frame":"input-frame","domain":"input-domain"}}
"#).toUTF8.data.toList

private def tensorBytes (columnFrame : String) : List UInt8 :=
  (r#"
{"format":"scicert-scientific-types/0.1","id":"tensor-original","kind":"tensor",
 "payload":{"rows":2,"columns":3,"unit":[1,0,-1,0,0,0,0],"row_frame":"output-frame",
 "column_frame":""# ++ columnFrame ++ r#"","row_domain":"output-domain","column_domain":"input-domain"}}
"#).toUTF8.data.toList

private def namedTensorBytes := tensorBytes "input-frame"
private def namedVectorSource := {vector.source with bytes := namedVectorBytes.length}
private def namedTensorSource := {source with bytes := namedTensorBytes.length}
private def namedLimits : GeoLean.Wire.Limits := {bytes := 512, depth := 8, nodes := 128}

private def originalInput : VectorType :=
  {vector with source := namedVectorSource, length := 3, length_positive := by decide}

private def originalMatrix : TensorType := {nonsquareTensor with source := namedTensorSource}

theorem versioned_vector_bytes_keep_exact_carrier :
    VectorType.decodeDeclarationBytes namedVectorSource namedVectorBytes namedLimits = some originalInput ∧
      originalInput.Carrier = (Fin 3 → ℚ) := by
  exact ⟨by decide +kernel, rfl⟩

theorem versioned_tensor_bytes_keep_exact_carrier :
    TensorType.decodeDeclarationBytes namedTensorSource namedTensorBytes namedLimits = some originalMatrix ∧
      originalMatrix.Carrier = (Fin 2 → Fin 3 → ℚ) := by
  exact ⟨by decide +kernel, rfl⟩

theorem versioned_original_pair_checks_and_contracts :
    (originalMatrix.contract? originalInput).isSome = true ∧
      originalMatrix.contractValue originalInput rfl rfl rfl ![![1,0,2], ![0,3,1]] ![2,3,4] = ![10,13] := by
  refine ⟨by decide +kernel, ?_⟩
  funext i
  fin_cases i <;> decide +kernel

theorem versioned_wrong_source_size_refused :
    (VectorType.decodeDeclarationBytes {namedVectorSource with bytes := namedVectorBytes.length + 1}
      namedVectorBytes namedLimits).isNone = true ∧
    (TensorType.decodeDeclarationBytes {namedTensorSource with bytes := namedTensorBytes.length + 1}
      namedTensorBytes namedLimits).isNone = true := by
  decide +kernel

theorem versioned_tensor_bytes_refuse_small_limit :
    (TensorType.decodeDeclarationBytes namedTensorSource namedTensorBytes
      {namedLimits with bytes := namedTensorBytes.length - 1}).isNone = true := by
  decide +kernel

private def changedTensorBytes := tensorBytes "other-frame"
private def changedTensorSource := {namedTensorSource with bytes := changedTensorBytes.length}
private def foreignColumn := {originalMatrix with source := changedTensorSource, columnFrame := "other-frame"}

theorem versioned_foreign_column_refused_for_contraction :
    TensorType.decodeDeclarationBytes changedTensorSource changedTensorBytes namedLimits = some foreignColumn ∧
      (foreignColumn.contract? originalInput).isNone = true := by
  decide +kernel

#print axioms original_vector_check_retains_indices_and_carrier
#print axioms zero_original_vector_extent_refused
#print axioms contraction_selects_exact_type
#print axioms contraction_values_are_exact
#print axioms changed_frame_refused
#print axioms changed_domain_refused
#print axioms changed_extent_refused
#print axioms shear_preserves_exact_rational_coordinates
#print axioms shear_round_trips_on_original_values
#print axioms original_nonsquare_tensor_check_and_carrier
#print axioms original_nonsquare_tensor_exact_coordinates
#print axioms zero_tensor_rows_refused
#print axioms zero_tensor_columns_refused
#print axioms original_wire_vector_indices_retained
#print axioms malformed_original_wire_frame_refused
#print axioms malformed_original_wire_dimension_refused
#print axioms original_vector_bytes_retain_exact_source_and_indices
#print axioms wrong_original_vector_byte_count_refused
#print axioms too_small_original_vector_byte_limit_refused
#print axioms versioned_vector_keeps_exact_named_references
#print axioms versioned_zero_vector_extent_refused
#print axioms versioned_invalid_vector_reference_refused
#print axioms versioned_tensor_keeps_exact_independent_indices
#print axioms versioned_tensor_invalid_row_reference_refused
#print axioms versioned_tensor_invalid_column_reference_refused
#print axioms versioned_vector_bytes_keep_exact_carrier
#print axioms versioned_tensor_bytes_keep_exact_carrier
#print axioms versioned_original_pair_checks_and_contracts
#print axioms versioned_wrong_source_size_refused
#print axioms versioned_tensor_bytes_refuse_small_limit
#print axioms versioned_foreign_column_refused_for_contraction

end GeoLean.TypedTensorContractionFixture

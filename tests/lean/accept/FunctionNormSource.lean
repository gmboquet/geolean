import GeoLean.General.SourceCorrespondence

namespace GeoLean.FunctionNormSourceFixture
open GeoLean.General MeasureTheory

private def source : SourceIndex := ⟨"function-norm", 0⟩
private def frame : CoordinateFrame := ⟨⟨"norm-frame", 0⟩, "reference", 2⟩
private def domain : Domain := ⟨⟨"norm-domain", 0⟩, frame, "channel", .none⟩

private def space (regularity : Regularity) : FunctionSpace where
  source := ⟨"norm-space", 0⟩
  domain := domain
  value := ⟨⟨"value", 0⟩, 1, {length := 1}, "norm-frame", domain.identifier, by decide⟩
  regularity := regularity
  domain_exact := rfl

theorem original_energy_and_euclidean_norms_admitted :
    (FunctionNorm.check source (space .sobolevH1) .energy (some 2)).map
        (fun norm => (norm.source, norm.kind, norm.weight)) = some (source, .energy, some 2) ∧
      (FunctionNorm.check source (space .continuous) .euclidean none).isSome = true := by
  decide +kernel

theorem zero_energy_weight_refused :
    (FunctionNorm.check source (space .sobolevH1) .energy (some 0)).isNone = true := by
  decide +kernel

theorem missing_weighted_norm_weight_refused :
    (FunctionNorm.check source (space .sobolevH1) .weightedEuclidean none).isNone = true := by
  decide +kernel

theorem non_h1_energy_space_refused :
    (FunctionNorm.check source (space .continuous) .energy (some 2)).isNone = true := by
  decide +kernel

private def finiteSpace : FunctionSpace where
  source := ⟨"finite-norm-space", 0⟩
  domain := domain
  value := ⟨⟨"finite-value", 0⟩, 3, {length := 1}, frame.source.digest, domain.identifier, by decide⟩
  regularity := .sobolevH1
  domain_exact := rfl

private def finiteValue : finiteSpace.value.Carrier := fun index =>
  match index.val with
  | 0 => 2
  | 1 => -1
  | _ => 3

theorem exact_plain_and_weighted_magnitudes :
    ((FunctionNorm.check source finiteSpace .euclidean none).bind
        (fun norm => norm.finiteSquaredValue finiteValue)) = some 14 ∧
      ((FunctionNorm.check source finiteSpace .weightedEuclidean (some 2)).bind
        (fun norm => norm.finiteSquaredValue finiteValue)) = some 28 := by
  decide +kernel

theorem changed_nonpositive_weight_refused :
    (FunctionNorm.check source finiteSpace .weightedEuclidean (some (-1))).isNone = true := by
  decide +kernel

theorem h1_energy_has_no_finite_euclidean_value :
    (FunctionNorm.check source finiteSpace .energy (some 2)).map
        (fun norm => norm.finiteSquaredValue finiteValue) = some none := by
  decide +kernel

private def l2Norm : FunctionNorm finiteSpace :=
  ⟨source, .l2Squared, some 2, by decide, by decide⟩

private noncomputable def pointMeasure : Measure ℝ := .dirac 0

theorem weighted_l2_over_original_measure :
    l2Norm.l2SquaredValue pointMeasure (fun _ => 3) = some 18 := by
  have accepted : FunctionNorm.check source finiteSpace .l2Squared (some 2) = some l2Norm := by
    rfl
  have squareIntegrable : Integrable (fun _ : ℝ => (3 : ℝ) ^ 2) pointMeasure := by
    unfold pointMeasure
    exact integrable_const _
  have result := (FunctionNorm.checked_l2_squared accepted pointMeasure
    (fun _ => 3) squareIntegrable).2.2.2.1
  rw [result, integral_const]
  norm_num [pointMeasure, Measure.real]

theorem changed_l2_weight_refused :
    (FunctionNorm.check source finiteSpace .l2Squared (some 0)).isNone = true := by
  decide +kernel

theorem euclidean_and_energy_have_no_measured_value :
    let field : ℝ → ℝ := fun _ => 3
    (FunctionNorm.check source finiteSpace .euclidean none).map
        (fun norm => norm.l2SquaredValue pointMeasure field) = some none ∧
      (FunctionNorm.check source finiteSpace .energy (some 2)).map
        (fun norm => norm.l2SquaredValue pointMeasure field) = some none := by
  constructor <;> rfl

#print axioms weighted_l2_over_original_measure
#print axioms changed_l2_weight_refused
#print axioms euclidean_and_energy_have_no_measured_value
#print axioms exact_plain_and_weighted_magnitudes
#print axioms changed_nonpositive_weight_refused
#print axioms h1_energy_has_no_finite_euclidean_value
#print axioms original_energy_and_euclidean_norms_admitted
#print axioms zero_energy_weight_refused
#print axioms missing_weighted_norm_weight_refused
#print axioms non_h1_energy_space_refused

end GeoLean.FunctionNormSourceFixture

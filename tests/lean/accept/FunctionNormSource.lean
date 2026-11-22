import GeoLean.General.ScientificTypes

namespace GeoLean.FunctionNormSourceFixture
open GeoLean.General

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

#print axioms original_energy_and_euclidean_norms_admitted
#print axioms zero_energy_weight_refused
#print axioms missing_weighted_norm_weight_refused
#print axioms non_h1_energy_space_refused

end GeoLean.FunctionNormSourceFixture

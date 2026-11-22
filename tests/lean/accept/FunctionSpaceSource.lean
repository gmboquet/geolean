import GeoLean.General.ScientificTypes

namespace GeoLean.FunctionSpaceSourceFixture
open GeoLean.General

private def source : SourceIndex := ⟨"function-space", 0⟩
private def frame : CoordinateFrame := ⟨⟨"function-frame", 0⟩, "reference", 2⟩
private def domain : Domain := ⟨⟨"function-domain", 0⟩, frame, "channel", .none⟩
private def value : VectorType :=
  ⟨⟨"function-value", 0⟩, 3, {length := 1}, frame.source.digest, domain.identifier, by decide⟩
private def space : FunctionSpace := ⟨source, domain, value, .sobolevH1, rfl⟩

theorem original_function_space_admitted :
    FunctionSpace.check source domain value .sobolevH1 = some space := by
  decide +kernel

theorem original_fields_and_value_carrier :
    space.source = source ∧ space.domain = domain ∧ space.regularity = .sobolevH1 ∧
      space.value.Carrier = (Fin 3 → ℚ) := by
  obtain ⟨exactSource, exactDomain, exactValue, exactRegularity, _⟩ :=
    FunctionSpace.check_source original_function_space_admitted
  exact ⟨exactSource, exactDomain, exactRegularity, congrArg VectorType.Carrier exactValue⟩

theorem foreign_value_frame_refused :
    (FunctionSpace.check source domain {value with frame := "foreign"} .sobolevH1).isNone = true := by
  decide +kernel

theorem foreign_value_domain_refused :
    (FunctionSpace.check source domain {value with domain := "foreign"} .sobolevH1).isNone = true := by
  decide +kernel

#print axioms original_function_space_admitted
#print axioms original_fields_and_value_carrier
#print axioms foreign_value_frame_refused
#print axioms foreign_value_domain_refused

end GeoLean.FunctionSpaceSourceFixture

import GeoLean.General.SourceCorrespondence

namespace GeoLean.ScientificSpaceSourceFixture
open GeoLean.General

private def source : SourceIndex := ⟨"scientific-space", 0⟩
private def frame : CoordinateFrame := ⟨⟨"frame", 0⟩, "reference", 2⟩
private def domain : Domain := ⟨⟨"domain", 0⟩, frame, "channel", .none⟩
private def boundary : Boundary := ⟨⟨"boundary", 0⟩, domain, ["wall", "outlet"]⟩
private def lengthUnit : GeoLean.Dimension := {length := 1}
private def space : ScientificSpace :=
  ⟨source, 3, lengthUnit, frame, domain, boundary, by decide⟩

theorem exact_space_accepted :
    ScientificSpace.check source 3 lengthUnit frame domain boundary = some space := by
  decide +kernel

theorem accepted_carrier_is_exact :
    space.vectorType.Carrier = (Fin 3 → ℚ) ∧ space.vectorType.frame = frame.source.digest ∧
      space.vectorType.domain = domain.identifier := by
  obtain ⟨_, _, _, frameExact, domainExact, carrierExact⟩ :=
    ScientificSpace.checked_vector_type exact_space_accepted
  exact ⟨carrierExact, frameExact, domainExact⟩

theorem zero_extent_refused :
    (ScientificSpace.check source 0 lengthUnit frame domain boundary).isNone = true := by
  decide +kernel

theorem changed_frame_refused :
    (ScientificSpace.check source 3 lengthUnit {frame with parent := "changed"} domain
      boundary).isNone = true := by
  decide +kernel

theorem changed_boundary_domain_refused :
    (ScientificSpace.check source 3 lengthUnit frame domain
      {boundary with domain := {domain with identifier := "different"}}).isNone = true := by
  decide +kernel

private def sampleSpace : ScientificSpace :=
  {space with source := ⟨"sample-space", 0⟩, extent := 2, extent_positive := by decide}

private def lawSource : SourceIndex := ⟨"selected-law", 0⟩

theorem original_probability_carriers_admitted :
    ProbabilityLaw.check lawSource "registered-finite" space sampleSpace =
      some ⟨lawSource, "registered-finite", space, sampleSpace⟩ := by
  decide +kernel

theorem missing_original_law_family_refused :
    (ProbabilityLaw.check lawSource "" space sampleSpace).isNone = true := by
  decide +kernel

theorem changed_law_sample_frame_refused :
    (ProbabilityLaw.check lawSource "registered-finite" space
      {sampleSpace with frame := {frame with parent := "foreign-frame"}}).isNone = true := by
  decide +kernel

theorem changed_law_parameter_boundary_refused :
    (ProbabilityLaw.check lawSource "registered-finite"
      {space with boundary := {boundary with domain := {domain with identifier := "other"}}}
      sampleSpace).isNone = true := by
  decide +kernel

private def originalLaw : ProbabilityLaw := ⟨lawSource, "registered-finite", space, sampleSpace⟩
private def variableSource : SourceIndex := ⟨"selected-variable", 0⟩

theorem exact_random_variable_admitted :
    RandomVariable.check variableSource originalLaw sampleSpace lengthUnit =
      some ⟨variableSource, originalLaw, sampleSpace, lengthUnit⟩ := by
  decide +kernel

theorem changed_variable_unit_refused :
    (RandomVariable.check variableSource originalLaw sampleSpace {time := 1}).isNone = true := by
  decide +kernel

theorem changed_variable_geometry_refused :
    (RandomVariable.check variableSource originalLaw
      {sampleSpace with frame := {frame with parent := "foreign"}} lengthUnit).isNone = true := by
  decide +kernel

theorem changed_variable_law_refused :
    (RandomVariable.check variableSource {originalLaw with family := ""} sampleSpace
      lengthUnit).isNone = true := by
  decide +kernel

#print axioms exact_random_variable_admitted
#print axioms changed_variable_unit_refused
#print axioms changed_variable_geometry_refused
#print axioms changed_variable_law_refused
#print axioms original_probability_carriers_admitted
#print axioms missing_original_law_family_refused
#print axioms changed_law_sample_frame_refused
#print axioms changed_law_parameter_boundary_refused
#print axioms exact_space_accepted
#print axioms accepted_carrier_is_exact
#print axioms zero_extent_refused
#print axioms changed_frame_refused
#print axioms changed_boundary_domain_refused

end GeoLean.ScientificSpaceSourceFixture

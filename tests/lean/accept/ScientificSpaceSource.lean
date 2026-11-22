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

#print axioms exact_space_accepted
#print axioms accepted_carrier_is_exact
#print axioms zero_extent_refused
#print axioms changed_frame_refused
#print axioms changed_boundary_domain_refused

end GeoLean.ScientificSpaceSourceFixture

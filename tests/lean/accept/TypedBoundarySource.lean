import GeoLean.General.ScientificTypes

namespace GeoLean.TypedBoundarySourceFixture
open GeoLean.General

private def source : SourceIndex := ⟨"typed-boundary", 0⟩
private def frame : CoordinateFrame := ⟨⟨"frame", 0⟩, "reference", 2⟩
private def domain : Domain := ⟨⟨"domain", 0⟩, frame, "channel", .none⟩
private def differentDomain : Domain := {domain with identifier := "outer-domain"}
private def lengthUnit : GeoLean.Dimension := {length := 1}

private def spaceFor (onDomain : Domain) : FunctionSpace where
  source := ⟨"field-space", 0⟩
  domain := onDomain
  value := ⟨⟨"state-vector", 0⟩, 1, lengthUnit, "frame", onDomain.identifier, by decide⟩
  regularity := .sobolevH1
  domain_exact := rfl

private def space := spaceFor domain
private def boundary : Boundary := ⟨⟨"boundary", 0⟩, domain, ["wall", "outlet"]⟩
private def wall : BoundaryCondition := ⟨"wall", .dirichlet, lengthUnit⟩
private def outlet : BoundaryCondition := ⟨"outlet", .neumann, {time := -1}⟩
private def conditions := [wall, outlet]

theorem checked_boundary_retains_original_order :
    (TypedBoundary.check source domain space boundary conditions).map
        (fun result => (result.source, result.boundary, result.conditions)) =
      some (source, boundary, conditions) := by
  decide +kernel

theorem different_boundary_domain_refused :
    (TypedBoundary.check source domain space {boundary with domain := differentDomain} conditions).isNone = true := by
  decide +kernel

theorem different_space_domain_refused :
    (TypedBoundary.check source domain (spaceFor differentDomain) boundary conditions).isNone = true := by
  decide +kernel

theorem changed_dirichlet_unit_refused :
    (TypedBoundary.check source domain space boundary [{wall with valueUnit := {time := 1}}, outlet]).isNone = true := by
  decide +kernel

#print axioms checked_boundary_retains_original_order
#print axioms different_boundary_domain_refused
#print axioms different_space_domain_refused
#print axioms changed_dirichlet_unit_refused

end GeoLean.TypedBoundarySourceFixture

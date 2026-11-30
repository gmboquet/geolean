import GeoLean.RiverFormation.R03.SurveyRegistrationControl

namespace GeoLean.RiverFormation.R03.SurveyRegistrationControl.ClayBanks

-- Half-open native EPSG:6339 screening support, in millimetres.
def patch : Support := ⟨553869000, 5410315000, 553879000, 5410325000⟩

-- The nominal search centre is rounded from the NGS catalog location for screening only.
def monument : Control :=
  { eastMm := 553874000
    northMm := 5410320000
    verticalKind := .datumConverted
    localVerticalRadiusMm := none
    sameVisibleSurface := false
    independent := false
    localResidualMm := none }

-- Table 10 gives project-level absolute 2-sigma accuracy of 45 mm.
def vendorAccuracy : Control := { monument with verticalKind := .siteAggregate }

theorem search_centre_inside_patch : patch.contains monument.eastMm monument.northMm := by
  decide +kernel

-- The original catalog height is 54 m. The observed ground values have this outward enclosure.
theorem catalog_height_inside_ground_enclosure : (53170 : Int) ≤ 54000 ∧ (54000 : Int) ≤ 54361 := by
  decide +kernel

theorem monument_has_no_admitted_radius : admittedRadius patch monument = none :=
  catalog_converted_inadmissible patch monument rfl

theorem vendor_statistic_has_no_admitted_radius : admittedRadius patch vendorAccuracy = none :=
  site_aggregate_inadmissible patch vendorAccuracy rfl

end GeoLean.RiverFormation.R03.SurveyRegistrationControl.ClayBanks

#print axioms GeoLean.RiverFormation.R03.SurveyRegistrationControl.admitted_radius_sound
#print axioms GeoLean.RiverFormation.R03.SurveyRegistrationControl.ClayBanks.search_centre_inside_patch
#print axioms GeoLean.RiverFormation.R03.SurveyRegistrationControl.ClayBanks.catalog_height_inside_ground_enclosure
#print axioms GeoLean.RiverFormation.R03.SurveyRegistrationControl.ClayBanks.monument_has_no_admitted_radius
#print axioms GeoLean.RiverFormation.R03.SurveyRegistrationControl.ClayBanks.vendor_statistic_has_no_admitted_radius

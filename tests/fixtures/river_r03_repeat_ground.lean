import GeoLean.RiverFormation.R03.SurveyRegistrationControl
import GeoLean.Wire.Fields

namespace GeoLean.RiverFormation.R03.SurveyRegistrationControl.RepeatGround

open GeoLean.Wire GeoLean.Wire.Fields

private def readBand : Value → Option (Int × Int)
  | .array [.integer lower, .integer upper] => if lower ≤ upper then some (lower, upper) else none
  | _ => none

private def readSurvey (value : Value) : Option (Int × Int) := do
  let .object survey := value | none
  let quantity ← field? survey "count" >>= natural? 1000000
  if quantity = 0 then none else field? survey "navd88_elevation_mm" >>= readBand

private def difference (early late : Int × Int) : Int × Int :=
  (late.1 - early.2, late.2 - early.1)

theorem difference_encloses (early late : Int × Int) {a b : Int}
    (first : early.1 ≤ a ∧ a ≤ early.2) (second : late.1 ≤ b ∧ b ≤ late.2) :
    (difference early late).1 ≤ b - a ∧ b - a ≤ (difference early late).2 := by
  unfold difference
  omega

private def readRepeat (value : Value) : Option (Int × Int) := do
  let .object record := value | none
  literal? "geolean-river-r03-nominal-repeat-ground/1" (← field? record "format")
  let early ← field? record "survey_2009" >>= readSurvey
  let late ← field? record "survey_2013" >>= readSurvey
  let observed ← field? record "differences_2013_minus_2009_navd88_mm" >>= readBand
  if difference early late = observed then some observed else none

private def original : List UInt8 :=
  (include_str "river_r03_repeat_ground/ground-repeat.json").toUTF8.data.toList

theorem measured_patch_difference : decodeBytes readRepeat original {} = some (-1155, 1197) := by
  decide +kernel

private def patch : Support := ⟨553869000, 5410315000, 553879000, 5410325000⟩

private def twoFlights : Control :=
  { eastMm := 553874000
    northMm := 5410320000
    verticalKind := .direct
    localVerticalRadiusMm := none
    sameVisibleSurface := false
    independent := true
    localResidualMm := none }

theorem repeat_range_has_no_local_radius : admittedRadius patch twoFlights = none := rfl

#print axioms difference_encloses
#print axioms measured_patch_difference
#print axioms repeat_range_has_no_local_radius

end GeoLean.RiverFormation.R03.SurveyRegistrationControl.RepeatGround

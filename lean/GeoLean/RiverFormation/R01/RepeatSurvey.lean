import Mathlib.Data.Rat.Defs

/-!
# A repeat survey on one fixed cross-section support

All observations below are nominal. Each triple uses the same valid cells at
both scans, separately for each selected diagnostic band.
-/

namespace GeoLean.RiverFormation.R01.RepeatSurvey

structure Section where
  openingLeft : ℚ
  openingCentre : ℚ
  openingRight : ℚ
  closingLeft : ℚ
  closingCentre : ℚ
  closingRight : ℚ

def Section.openingTrough (crossSection : Section) : Prop :=
  crossSection.openingCentre < crossSection.openingLeft ∧ crossSection.openingCentre < crossSection.openingRight

instance (crossSection : Section) : Decidable crossSection.openingTrough :=
  inferInstanceAs (Decidable (_ ∧ _))

def Section.closingTrough (crossSection : Section) : Prop :=
  crossSection.closingCentre < crossSection.closingLeft ∧ crossSection.closingCentre < crossSection.closingRight

instance (crossSection : Section) : Decidable crossSection.closingTrough :=
  inferInstanceAs (Decidable (_ ∧ _))

def Section.nominalPersistence (crossSection : Section) : Prop :=
  crossSection.closingLeft = crossSection.openingLeft ∧ crossSection.closingCentre = crossSection.openingCentre ∧
    crossSection.closingRight = crossSection.openingRight

instance (crossSection : Section) : Decidable crossSection.nominalPersistence :=
  inferInstanceAs (Decidable (_ ∧ _))

def Section.firstObservedTrough (crossSection : Section) : Prop :=
  ¬crossSection.openingTrough ∧ crossSection.closingTrough

theorem Section.openingTrough_excludes_firstObservation (crossSection : Section)
    (opening : crossSection.openingTrough) : ¬crossSection.firstObservedTrough :=
  fun change => change.1 opening

theorem Section.centre_median_changed_excludes_nominalPersistence (crossSection : Section)
    (changed : crossSection.closingCentre ≠ crossSection.openingCentre) : ¬crossSection.nominalPersistence :=
  fun persistent => changed persistent.2.1

end GeoLean.RiverFormation.R01.RepeatSurvey

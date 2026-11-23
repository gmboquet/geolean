import GeoLean.Validation.DatedControlCalibration

/-! A dated material and the section in which it is found have a
registered physical relationship. The observed date is transported to
deposition with exactly that mechanism's warranted direction and width. -/
namespace GeoLean.Validation.DatedControls

open SharedSystematicConsistency (Band realBand)

inductive Mechanism where
  | inSitu
  | reworked (lead : Option Band)
  | mixed
  deriving DecidableEq

def Mechanism.Valid : Mechanism → Prop
  | .reworked (some band) => 0 ≤ band.1 ∧ band.1 ≤ band.2
  | _ => True

instance (mechanism : Mechanism) : Decidable mechanism.Valid := by
  cases mechanism with
  | inSitu | mixed => exact inferInstanceAs (Decidable True)
  | reworked lead => cases lead <;> unfold Mechanism.Valid <;> infer_instance

def Mechanism.Relates (mechanism : Mechanism) (material deposition : ℝ) : Prop :=
  match mechanism with
  | .inSitu => material = deposition
  | .reworked none => deposition ≤ material
  | .reworked (some lead) => material - deposition ∈ realBand lead
  | .mixed => True

inductive AgeConstraint where
  | bounded (band : Band)
  | atMost (olderBound : ℚ)
  | unresolved
  deriving DecidableEq

def AgeConstraint.Contains (constraint : AgeConstraint) (deposition : ℝ) : Prop :=
  match constraint with
  | .bounded band => deposition ∈ realBand band
  | .atMost olderBound => deposition ≤ (olderBound : ℝ)
  | .unresolved => True

def Mechanism.project (mechanism : Mechanism) (material : Band) : AgeConstraint :=
  match mechanism with
  | .inSitu => .bounded material
  | .reworked none => .atMost material.2
  | .reworked (some lead) => .bounded (material.1 - lead.2, material.2 - lead.1)
  | .mixed => .unresolved

theorem Mechanism.project_sound (mechanism : Mechanism) (band : Band) {material deposition : ℝ}
    (observed : material ∈ realBand band) (interpreted : mechanism.Relates material deposition) :
    (mechanism.project band).Contains deposition := by
  cases mechanism with
  | inSitu =>
    have equal : material = deposition := interpreted
    simpa only [Mechanism.project, AgeConstraint.Contains, ← equal] using observed
  | reworked lead =>
    cases lead with
    | none => exact interpreted.trans observed.2
    | some range =>
      have exactRange : material - deposition ∈ realBand range := interpreted
      simp only [Mechanism.project, AgeConstraint.Contains, realBand, Set.mem_Icc, Rat.cast_sub]
      exact ⟨by linarith [observed.1, exactRange.2], by linarith [observed.2, exactRange.1]⟩
  | mixed => trivial

theorem Mechanism.registered_reworked_age {lead : Band} {material deposition : ℝ}
    (adopted : (Mechanism.reworked (some lead)).Valid)
    (physical : (Mechanism.reworked (some lead)).Relates material deposition) :
    deposition ≤ material := by
  have greatest : (lead.1 : ℝ) ≤ material - deposition := physical.1
  have nonnegative : (0 : ℝ) ≤ lead.1 := by exact_mod_cast adopted.1
  linarith

#print axioms Mechanism.project_sound
#print axioms Mechanism.registered_reworked_age

end GeoLean.Validation.DatedControls

import Init.Data.Int.Order

/-!
# Local survey registration controls

Eligibility requires an independent observed height on the same visible surface as the candidate's
local comparison. The host supplies these premises from the adopted records. The returned radius
is the declared evidence limit for this tie. A reach-wide error bound requires separate evidence.
-/

namespace GeoLean.RiverFormation.R03.SurveyRegistrationControl

structure Support where
  westMm : Int
  southMm : Int
  eastMm : Int
  northMm : Int

/-- Half-open projected support in exact integer millimetres. -/
def Support.contains (support : Support) (eastMm northMm : Int) : Prop :=
  support.westMm ≤ eastMm ∧ eastMm < support.eastMm ∧
  support.southMm ≤ northMm ∧ northMm < support.northMm

instance (support : Support) (eastMm northMm : Int) :
    Decidable (support.contains eastMm northMm) := by
  unfold Support.contains
  infer_instance

inductive VerticalKind
  /-- A directly observed local height in NAVD88. -/
  | direct
  /-- An elevation produced by a datum conversion. -/
  | datumConverted
  /-- An accuracy statistic for the wider survey project. -/
  | siteAggregate
  deriving DecidableEq

structure Control where
  eastMm : Int
  northMm : Int
  verticalKind : VerticalKind
  localVerticalRadiusMm : Option Nat
  sameVisibleSurface : Bool
  independent : Bool
  localResidualMm : Option Int

private def passes (support : Support) (control : Control) (radius : Nat) (residual : Int) : Prop :=
  support.contains control.eastMm control.northMm ∧ control.verticalKind = .direct ∧
    control.sameVisibleSurface = true ∧ control.independent = true ∧ residual.natAbs ≤ radius

private instance (support : Support) (control : Control) (radius : Nat) (residual : Int) :
    Decidable (passes support control radius residual) := by
  unfold passes
  infer_instance

def admittedRadius (support : Support) (control : Control) : Option Nat :=
  match control.localVerticalRadiusMm, control.localResidualMm with
  | some radius, some residual =>
      if passes support control radius residual then some radius else none
  | _, _ => none

theorem admitted_radius_sound {support : Support} {control : Control} {radius : Nat}
    (admitted : admittedRadius support control = some radius) :
    support.contains control.eastMm control.northMm ∧ control.verticalKind = .direct ∧
    control.sameVisibleSurface = true ∧ control.independent = true ∧
    control.localVerticalRadiusMm = some radius ∧
    ∃ residual, control.localResidualMm = some residual ∧ residual.natAbs ≤ radius := by
  cases localRadius : control.localVerticalRadiusMm with
  | none => simp [admittedRadius, localRadius] at admitted
  | some limit =>
    cases localResidual : control.localResidualMm with
    | none => simp [admittedRadius, localRadius, localResidual] at admitted
    | some residual =>
      simp only [admittedRadius, localRadius, localResidual] at admitted
      split at admitted
      · rename_i passed
        cases admitted
        obtain ⟨contained, direct, sameSurface, independent, bounded⟩ := passed
        exact ⟨contained, direct, sameSurface, independent, rfl, residual, rfl, bounded⟩
      · contradiction

theorem catalog_converted_inadmissible (support : Support) (control : Control)
    (converted : control.verticalKind = .datumConverted) : admittedRadius support control = none := by
  cases admitted : admittedRadius support control with
  | none => rfl
  | some radius =>
    have direct := (admitted_radius_sound admitted).2.1
    simp [converted] at direct

theorem site_aggregate_inadmissible (support : Support) (control : Control)
    (aggregate : control.verticalKind = .siteAggregate) : admittedRadius support control = none := by
  cases admitted : admittedRadius support control with
  | none => rfl
  | some radius =>
    have direct := (admitted_radius_sound admitted).2.1
    simp [aggregate] at direct

end GeoLean.RiverFormation.R03.SurveyRegistrationControl

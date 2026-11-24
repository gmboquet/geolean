import GeoLean.General.ScientificTypes
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Retrospective perimeter error attribution. A complete request bounds one
reused baseline error and a separate sum of per-observation effects. Missing
physical or numerical evidence does not become a zero-width channel. -/
namespace GeoLean.Wildfire.R03.RetrospectiveErrorChannels

open GeoLean.General

inductive Channel where
  | sharedReleaseOffset
  | calibrationResidual
  | holdoutResidual
  | numerical
  | coupling
  | structural
  | surrogate
  | inference
  deriving DecidableEq, Repr

def targetChannels : List Channel :=
  [.holdoutResidual, .numerical, .coupling, .structural, .surrogate, .inference]

def requiredChannels : List Channel := .calibrationResidual :: targetChannels

structure Radii where
  sharedReleaseOffset : Option ℚ
  calibrationResidual : Option ℚ
  holdoutResidual : Option ℚ
  numerical : Option ℚ
  coupling : Option ℚ
  structural : Option ℚ
  surrogate : Option ℚ
  inference : Option ℚ
  deriving DecidableEq

def Radii.original (radii : Radii) : Channel → Option ℚ
  | .sharedReleaseOffset => radii.sharedReleaseOffset
  | .calibrationResidual => radii.calibrationResidual
  | .holdoutResidual => radii.holdoutResidual
  | .numerical => radii.numerical
  | .coupling => radii.coupling
  | .structural => radii.structural
  | .surrogate => radii.surrogate
  | .inference => radii.inference

def Radii.missing (radii : Radii) : List Channel :=
  requiredChannels.filter fun channel => (radii.original channel).isNone

theorem Radii.mem_missing_iff {radii : Radii} {channel : Channel} :
    channel ∈ radii.missing ↔ channel ∈ requiredChannels ∧ radii.original channel = none := by
  simp [Radii.missing]

private def Radii.closedRadius (radii : Radii) (channel : Channel) : ℚ :=
  (radii.original channel).getD 0

private theorem Radii.original_when_complete {radii : Radii} (complete : radii.missing = [])
    {channel : Channel} (required : channel ∈ requiredChannels) :
    radii.original channel = some (radii.closedRadius channel) := by
  cases original : radii.original channel with
  | none =>
    have missing := Radii.mem_missing_iff.mpr ⟨required, original⟩
    simp [complete] at missing
  | some radius => simp [Radii.closedRadius, original]

def Radii.Valid (radii : Radii) : Prop :=
  ∀ channel ∈ .sharedReleaseOffset :: requiredChannels, 0 ≤ radii.closedRadius channel

instance (radii : Radii) : Decidable radii.Valid := by
  unfold Radii.Valid
  infer_instance

structure Support where
  request : SourceIndex
  uncertainty : SourceIndex
  incident : String
  archive : SourceIndex
  perimeterLayer : SourceIndex
  baseline : SourceIndex
  comparisonWindow : SourceIndex
  deriving DecidableEq

structure Selection where
  version : String
  model : String
  areaUnit : String
  support : Support
  radii : Radii
  deriving DecidableEq

def Selection.Valid (selection : Selection) : Prop :=
  selection.version = "geolean-wildfire-r03-error-channels/1" ∧
    selection.model = "shared-release-offset-and-reused-baseline-error/v1" ∧
    selection.areaUnit = "GIS acres" ∧ selection.radii.Valid

instance (selection : Selection) : Decidable selection.Valid := by
  unfold Selection.Valid
  infer_instance

inductive Report where
  | bounded (sharedBaseline target : ℚ)
  | unresolved (missing : List Channel)
  deriving DecidableEq, Repr

def calculate (radii : Radii) : Report :=
  if radii.missing = [] then
    .bounded (radii.closedRadius .calibrationResidual)
      (targetChannels.map radii.closedRadius).sum
  else .unresolved radii.missing

def accepts (selected proposed : Selection) (reported : Report) : Bool :=
  decide (proposed = selected ∧ selected.Valid ∧ reported = calculate selected.radii)

theorem checked_open_roles {selected proposed : Selection} {missing : List Channel}
    (accepted : accepts selected proposed (.unresolved missing) = true) :
    proposed = selected ∧ missing ≠ [] ∧
      ∀ channel, channel ∈ missing ↔ channel ∈ requiredChannels ∧ selected.radii.original channel = none := by
  obtain ⟨same, _, report⟩ := of_decide_eq_true accepted
  unfold calculate at report
  split at report
  · cases report
  · rename_i incomplete
    cases report
    exact ⟨same, incomplete, fun _ => Radii.mem_missing_iff⟩

private theorem abs_sum_map_le {α : Type} (slots : List α) (values radii : α → ℚ)
    (bounded : ∀ slot ∈ slots, |values slot| ≤ radii slot) :
    |(slots.map values).sum| ≤ (slots.map radii).sum := by
  induction slots with
  | nil => simp
  | cons slot rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add (bounded slot (by simp))
      (ih (fun next mem => bounded next (List.mem_cons_of_mem _ mem))))

/-- The shared baseline stays one error across the entire selected window.
Each comparison may have its own target effects; the triangle inequality
bounds their sum without an independence assumption. -/
theorem checked_bounded_budget {selected proposed : Selection} {sharedBaseline target : ℚ}
    (accepted : accepts selected proposed (.bounded sharedBaseline target) = true)
    {Row : Type} (baselineError : ℚ) (effects : Row → Channel → ℚ)
    (baselineBound : ∀ cap, selected.radii.original .calibrationResidual = some cap → |baselineError| ≤ cap)
    (targetBounds : ∀ row channel, channel ∈ targetChannels → ∀ cap,
      selected.radii.original channel = some cap → |effects row channel| ≤ cap) :
    proposed = selected ∧ selected.radii.missing = [] ∧ |baselineError| ≤ sharedBaseline ∧
      ∀ row, |(targetChannels.map (effects row)).sum| ≤ target := by
  obtain ⟨same, _, report⟩ := of_decide_eq_true accepted
  unfold calculate at report
  split at report
  · rename_i complete
    cases report
    refine ⟨same, complete, baselineBound _ (Radii.original_when_complete complete (by simp [requiredChannels])), ?_⟩
    intro row
    apply abs_sum_map_le
    intro channel member
    exact targetBounds row channel member _
      (Radii.original_when_complete complete (List.mem_cons_of_mem _ member))
  · cases report

end GeoLean.Wildfire.R03.RetrospectiveErrorChannels

import GeoLean.Coupling.ReactionConstitutiveBalance

/-! Passive receiving-water volume accounting over two exact adjacent ledger
windows. The same intermediate stock is used in each window's residual. -/
namespace GeoLean.HAB.R04.ReceivingWater

open GeoLean.General
open GeoLean.Coupling.ReactionConstitutiveBalance (Band)

def addBands (left right : Band) : Band :=
  ⟨left.lower + right.lower, left.upper + right.upper⟩

private theorem add_enclosed {left right : Band} {x y : ℚ}
    (leftIn : left.Contains x) (rightIn : right.Contains y) :
    (addBands left right).Contains (x + y) :=
  ⟨add_le_add leftIn.1 rightIn.1, add_le_add leftIn.2 rightIn.2⟩

def volumeBand (band : Band) : Prop := 0 ≤ band.lower ∧ band.lower ≤ band.upper

instance (band : Band) : Decidable (volumeBand band) := by
  unfold volumeBand
  infer_instance

structure Window where
  start : ℚ
  finish : ℚ
  deriving DecidableEq

structure Support where
  request : SourceIndex
  receiverInput : SourceIndex
  arrivalReceipt : SourceIndex
  configuration : SourceIndex
  observations : SourceIndex
  receiver : String
  epoch : String
  first : Window
  second : Window
  deriving DecidableEq

structure Row where
  window : Window
  endVolume : Band
  waterExport : Band
  waterArrival : Band
  deriving DecidableEq

def Row.Valid (row : Row) : Prop :=
  row.window.start < row.window.finish ∧ volumeBand row.endVolume ∧
    volumeBand row.waterExport ∧ volumeBand row.waterArrival

instance (row : Row) : Decidable row.Valid := by
  unfold Row.Valid
  infer_instance

structure Selection where
  version : String
  support : Support
  openingVolume : Band
  first : Row
  second : Row
  tolerance : ℚ
  deriving DecidableEq

def Selection.Valid (selected : Selection) : Prop :=
  selected.version = "geolean-hab-r04-receiving-water/1" ∧
    selected.first.window = selected.support.first ∧ selected.second.window = selected.support.second ∧
    selected.first.window.finish = selected.second.window.start ∧
    volumeBand selected.openingVolume ∧ selected.first.Valid ∧ selected.second.Valid ∧ 0 ≤ selected.tolerance

instance (selected : Selection) : Decidable selected.Valid := by
  unfold Selection.Valid
  infer_instance

def residual (opening closing exported delivered : ℚ) : ℚ :=
  (closing + exported) - (opening + delivered)

def residualRange (opening closing exported delivered : Band) : Band :=
  (addBands closing exported).sub (addBands opening delivered)

private theorem residual_enclosed {opening closing exported delivered : Band}
    {first last outgoingVolume arrival : ℚ}
    (old : opening.Contains first) (new : closing.Contains last)
    (outgoing : exported.Contains outgoingVolume) (incoming : delivered.Contains arrival) :
    (residualRange opening closing exported delivered).Contains (residual first last outgoingVolume arrival) :=
  Band.sub_contains (add_enclosed new outgoing) (add_enclosed old incoming)

theorem shared_stock_cancels (opening middle closing export₁ export₂ arrival₁ arrival₂ : ℚ) :
    residual opening middle export₁ arrival₁ + residual middle closing export₂ arrival₂ =
    residual opening closing (export₁ + export₂) (arrival₁ + arrival₂) := by
  unfold residual
  ring

inductive Decision where
  | within
  | adverse
  | unresolved
  deriving DecidableEq, Repr

def assess (range : Band) (tolerance : ℚ) : Decision :=
  if range.upper < -tolerance ∨ tolerance < range.lower then .adverse
  else if -tolerance ≤ range.lower ∧ range.upper ≤ tolerance then .within else .unresolved

def Decision.Sound (decision : Decision) (value tolerance : ℚ) : Prop :=
  match decision with
  | .within => -tolerance ≤ value ∧ value ≤ tolerance
  | .adverse => value < -tolerance ∨ tolerance < value
  | .unresolved => True

theorem assess_sound {range : Band} {tolerance value : ℚ} (inRange : range.Contains value) :
    (assess range tolerance).Sound value tolerance := by
  unfold assess
  split
  · rename_i adverse
    exact adverse.elim (fun low => Or.inl (lt_of_le_of_lt inRange.2 low))
      (fun high => Or.inr (lt_of_lt_of_le high inRange.1))
  · split
    · rename_i within
      exact ⟨within.1.trans inRange.1, inRange.2.trans within.2⟩
    · trivial

structure Component where
  range : Band
  decision : Decision
  deriving DecidableEq

def Component.Evidence (component : Component) (value tolerance : ℚ) : Prop :=
  component.range.Contains value ∧ component.decision.Sound value tolerance

private def Component.from (tolerance : ℚ) (range : Band) : Component := ⟨range, assess range tolerance⟩

private theorem Component.from_enclosed {range : Band} {tolerance value : ℚ} (inRange : range.Contains value) :
    (Component.from tolerance range).Evidence value tolerance :=
  ⟨inRange, assess_sound inRange⟩

structure Report where
  first : Component
  second : Component
  horizon : Component
  deriving DecidableEq

def calculate (selected : Selection) : Report :=
  let a := selected.first
  let b := selected.second
  let component := Component.from selected.tolerance
  ⟨component (residualRange selected.openingVolume a.endVolume a.waterExport a.waterArrival),
    component (residualRange a.endVolume b.endVolume b.waterExport b.waterArrival),
    component (residualRange selected.openingVolume b.endVolume
      (addBands a.waterExport b.waterExport) (addBands a.waterArrival b.waterArrival))⟩

def accepts (selected submitted : Selection) (report : Report) : Bool :=
  decide (submitted = selected ∧ selected.Valid ∧ report = calculate selected)

theorem checked_partition_balance {selected submitted : Selection} {report : Report}
    (accepted : accepts selected submitted report = true)
    {opening middle closing export₁ export₂ arrival₁ arrival₂ : ℚ}
    (initial : selected.openingVolume.Contains opening)
    (common : selected.first.endVolume.Contains middle) (final : selected.second.endVolume.Contains closing)
    (out₁ : selected.first.waterExport.Contains export₁) (out₂ : selected.second.waterExport.Contains export₂)
    (in₁ : selected.first.waterArrival.Contains arrival₁) (in₂ : selected.second.waterArrival.Contains arrival₂) :
    let first := residual opening middle export₁ arrival₁
    let second := residual middle closing export₂ arrival₂
    submitted = selected ∧ selected.Valid ∧
      report.first.Evidence first selected.tolerance ∧ report.second.Evidence second selected.tolerance ∧
      report.horizon.Evidence (first + second) selected.tolerance := by
  obtain ⟨same, valid, rfl⟩ := of_decide_eq_true accepted
  dsimp
  refine ⟨same, valid, Component.from_enclosed (residual_enclosed initial common out₁ in₁),
    Component.from_enclosed (residual_enclosed common final out₂ in₂), ?_⟩
  rw [shared_stock_cancels]
  exact Component.from_enclosed
    (residual_enclosed initial final (add_enclosed out₁ out₂) (add_enclosed in₁ in₂))

end GeoLean.HAB.R04.ReceivingWater

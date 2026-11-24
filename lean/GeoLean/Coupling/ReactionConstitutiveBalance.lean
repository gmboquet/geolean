import GeoLean.General.ScientificTypes

/-! Conditional stock and balance enclosures on one registered affine material
branch. The adopter supplies the original chart, extent tube and physical flux
enclosures. -/
namespace GeoLean.Coupling.ReactionConstitutiveBalance

open GeoLean.General

structure Band where
  lower : ℚ
  upper : ℚ
  deriving DecidableEq

def Band.Contains (band : Band) (value : ℚ) : Prop := band.lower ≤ value ∧ value ≤ band.upper

def Band.Inside (band domain : Band) : Prop :=
  domain.lower ≤ band.lower ∧ band.lower ≤ band.upper ∧ band.upper ≤ domain.upper

instance (band domain : Band) : Decidable (band.Inside domain) := by
  unfold Band.Inside
  infer_instance

def Band.sub (left right : Band) : Band := ⟨left.lower - right.upper, left.upper - right.lower⟩

theorem Band.sub_contains {left right : Band} {x y : ℚ}
    (hx : left.Contains x) (hy : right.Contains y) : (left.sub right).Contains (x - y) :=
  ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

structure Affine where
  intercept : ℚ
  slope : ℚ
  deriving DecidableEq

def Affine.atExtent (law : Affine) (extent : ℚ) : ℚ := law.intercept + law.slope * extent

def Affine.range (law : Affine) (band : Band) : Band :=
  ⟨min (law.atExtent band.lower) (law.atExtent band.upper),
    max (law.atExtent band.lower) (law.atExtent band.upper)⟩

theorem Affine.range_encloses (law : Affine) {band : Band} {extent : ℚ}
    (within : band.Contains extent) : (law.range band).Contains (law.atExtent extent) := by
  change min _ _ ≤ _ ∧ _ ≤ max _ _
  by_cases slope : 0 ≤ law.slope
  · exact ⟨(min_le_left _ _).trans (add_le_add_left (mul_le_mul_of_nonneg_left within.1 slope) _),
      (add_le_add_left (mul_le_mul_of_nonneg_left within.2 slope) _).trans (le_max_right _ _)⟩
  · have nonpositive := (le_of_not_ge slope)
    exact ⟨(min_le_right _ _).trans (add_le_add_left (mul_le_mul_of_nonpos_left within.2 nonpositive) _),
      (add_le_add_left (mul_le_mul_of_nonpos_left within.1 nonpositive) _).trans (le_max_left _ _)⟩

theorem Affine.change_eq (law : Affine) (before after : ℚ) :
    law.atExtent after - law.atExtent before = law.slope * (after - before) := by
  unfold atExtent
  ring

def Affine.changeRange (law : Affine) (initial final : Band) : Band :=
  (⟨0, law.slope⟩ : Affine).range (final.sub initial)

theorem Affine.change_enclosed (law : Affine) {initial final : Band} {before after : ℚ}
    (initialValue : initial.Contains before) (finalValue : final.Contains after) :
    (law.changeRange initial final).Contains (law.atExtent after - law.atExtent before) := by
  rw [law.change_eq]
  simpa only [changeRange, atExtent, zero_add] using
    (⟨0, law.slope⟩ : Affine).range_encloses (Band.sub_contains finalValue initialValue)

theorem Affine.common_offset_cancels (law : Affine) (before after offset : ℚ) :
    law.atExtent (after + offset) - law.atExtent (before + offset) =
      law.atExtent after - law.atExtent before := by
  rw [law.change_eq, law.change_eq]
  ring

structure Balance where
  stock : Affine
  inflow : Band
  exported : Band
  deriving DecidableEq

def Balance.Valid (balance : Balance) : Prop :=
  0 ≤ balance.inflow.lower ∧ balance.inflow.lower ≤ balance.inflow.upper ∧
  0 ≤ balance.exported.lower ∧ balance.exported.lower ≤ balance.exported.upper

instance (balance : Balance) : Decidable balance.Valid := by
  unfold Balance.Valid
  infer_instance

def Balance.residual (balance : Balance) (before after incoming outgoing : ℚ) : ℚ :=
  incoming - outgoing - (balance.stock.atExtent after - balance.stock.atExtent before)

def Balance.residualRange (balance : Balance) (initial final : Band) : Band :=
  (balance.inflow.sub balance.exported).sub (balance.stock.changeRange initial final)

theorem Balance.residual_enclosed (balance : Balance) {initial final : Band}
    {before after incoming outgoing : ℚ} (initialValue : initial.Contains before)
    (finalValue : final.Contains after) (inlet : balance.inflow.Contains incoming)
    (outlet : balance.exported.Contains outgoing) :
    (balance.residualRange initial final).Contains (balance.residual before after incoming outgoing) :=
  Band.sub_contains (Band.sub_contains inlet outlet) (balance.stock.change_enclosed initialValue finalValue)

inductive Branch where
  | loading
  | unloading
  deriving DecidableEq

inductive Role where
  | baseline
  | reaction
  | flow
  deriving DecidableEq

structure Support where
  request : SourceIndex
  protocol : SourceIndex
  model : SourceIndex
  chart : SourceIndex
  law : SourceIndex
  balanceInputs : SourceIndex
  runRequest : SourceIndex
  trajectory : SourceIndex
  datum : SourceIndex
  material : String
  controlVolume : String
  branch : Branch
  role : Role
  volume : ℚ
  start : ℚ
  finish : ℚ
  deriving DecidableEq

structure Selection where
  support : Support
  domain : Band
  initial : Band
  final : Band
  tube : List Band
  mass : Balance
  energy : Balance
  deriving DecidableEq

def Selection.FullTubeInside (selected : Selection) : Prop :=
  selected.initial.Inside selected.domain ∧ selected.final.Inside selected.domain ∧
    selected.tube ≠ [] ∧ (∀ band ∈ selected.tube, band.Inside selected.domain)

instance (selected : Selection) : Decidable selected.FullTubeInside := by
  unfold Selection.FullTubeInside
  infer_instance

def Selection.Valid (selected : Selection) : Prop :=
  (0 < selected.support.volume ∧ selected.support.start < selected.support.finish ∧
    0 ≤ selected.domain.lower ∧ selected.domain.lower < selected.domain.upper ∧ selected.domain.upper ≤ 1) ∧
  selected.FullTubeInside ∧ selected.mass.Valid ∧ selected.energy.Valid

instance (selected : Selection) : Decidable selected.Valid := by
  unfold Selection.Valid
  infer_instance

structure Checked (selected received : Selection) : Type where
  original : received = selected
  valid : selected.Valid

def check (selected received : Selection) : Option (Checked selected received) :=
  if valid : received = selected ∧ selected.Valid then some ⟨valid.1, valid.2⟩ else none

theorem check_accepts (selected received : Selection) :
    (check selected received).isSome = true ↔ received = selected ∧ selected.Valid := by
  unfold check
  split <;> simp_all

theorem Checked.encloses_balances {selected received : Selection} (checked : Checked selected received)
    {before after massIn massOut energyIn energyOut : ℚ}
    (initialValue : selected.initial.Contains before) (finalValue : selected.final.Contains after)
    (massIncoming : selected.mass.inflow.Contains massIn) (massOutgoing : selected.mass.exported.Contains massOut)
    (energyIncoming : selected.energy.inflow.Contains energyIn)
    (energyOutgoing : selected.energy.exported.Contains energyOut) :
    received.support = selected.support ∧ selected.FullTubeInside ∧
    (selected.mass.residualRange selected.initial selected.final).Contains
      (selected.mass.residual before after massIn massOut) ∧
    (selected.energy.residualRange selected.initial selected.final).Contains
      (selected.energy.residual before after energyIn energyOut) :=
  ⟨congrArg Selection.support checked.original, checked.valid.2.1,
    selected.mass.residual_enclosed initialValue finalValue massIncoming massOutgoing,
    selected.energy.residual_enclosed initialValue finalValue energyIncoming energyOutgoing⟩

#print axioms Affine.range_encloses
#print axioms Affine.change_eq
#print axioms Affine.change_enclosed
#print axioms Affine.common_offset_cancels
#print axioms Balance.residual_enclosed
#print axioms check_accepts
#print axioms Checked.encloses_balances

end GeoLean.Coupling.ReactionConstitutiveBalance

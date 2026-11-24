import GeoLean.General.ScientificTypes

/-! One registered internal coastal outfall and accounting period. The adopter
authenticates the original window, mesh support and whole-period projection. -/
namespace GeoLean.Flooding.R02.CoastalOutfall

open GeoLean.General

structure Band where
  lower : ℚ
  upper : ℚ
  deriving DecidableEq

def Band.Contains (band : Band) (value : ℚ) : Prop := band.lower ≤ value ∧ value ≤ band.upper

def Band.sub (left right : Band) : Band := ⟨left.lower - right.upper, left.upper - right.lower⟩

theorem Band.sub_contains {left right : Band} {x y : ℚ}
    (hx : left.Contains x) (hy : right.Contains y) : (left.sub right).Contains (x - y) :=
  ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

def Band.scale (band : Band) (factor : ℚ) : Band :=
  ⟨min (band.lower * factor) (band.upper * factor), max (band.lower * factor) (band.upper * factor)⟩

theorem Band.scale_contains {band : Band} {x : ℚ} (hx : band.Contains x) (factor : ℚ) :
    (band.scale factor).Contains (x * factor) := by
  by_cases factorSign : 0 ≤ factor
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx.1 factorSign),
      (mul_le_mul_of_nonneg_right hx.2 factorSign).trans (le_max_right _ _)⟩
  · have nonpositive := le_of_not_ge factorSign
    exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx.2 nonpositive),
      (mul_le_mul_of_nonpos_right hx.1 nonpositive).trans (le_max_left _ _)⟩

/-- Nonnegative conductance is monotone in the signed stage head. -/
def Band.conductanceProduct (conductance head : Band) : Band :=
  ⟨(conductance.scale head.lower).lower, (conductance.scale head.upper).upper⟩

theorem Band.conductance_product_contains {conductance head : Band} {k h : ℚ}
    (insideK : conductance.Contains k) (insideHead : head.Contains h) (nonnegative : 0 ≤ k) :
    (conductance.conductanceProduct head).Contains (k * h) :=
  ⟨(Band.scale_contains insideK head.lower).1.trans (mul_le_mul_of_nonneg_left insideHead.1 nonnegative),
    (mul_le_mul_of_nonneg_left insideHead.2 nonnegative).trans (Band.scale_contains insideK head.upper).2⟩

def Band.negate (band : Band) : Band := ⟨-band.upper, -band.lower⟩

theorem Band.negate_contains {band : Band} {x : ℚ} (inside : band.Contains x) :
    band.negate.Contains (-x) :=
  ⟨neg_le_neg inside.2, neg_le_neg inside.1⟩

def Band.positive (band : Band) : Band := ⟨max 0 band.lower, max 0 band.upper⟩

theorem Band.positive_contains {band : Band} {x : ℚ} (inside : band.Contains x) :
    band.positive.Contains (max 0 x) :=
  ⟨max_le_max le_rfl inside.1, max_le_max le_rfl inside.2⟩

inductive Gate where
  | bidirectional
  | outflowOnly
  | closed
  deriving DecidableEq

def Gate.flow (gate : Gate) (signed : ℚ) : ℚ :=
  match gate with
  | .bidirectional => signed
  | .outflowOnly => min 0 signed
  | .closed => 0

theorem Gate.flow_monotone (gate : Gate) : Monotone gate.flow := by
  intro lower upper order
  cases gate with
  | bidirectional => exact order
  | outflowOnly => exact min_le_min le_rfl order
  | closed => exact le_rfl

def Gate.band (gate : Gate) (range : Band) : Band := ⟨gate.flow range.lower, gate.flow range.upper⟩

theorem Gate.band_contains (gate : Gate) {range : Band} {x : ℚ} (inside : range.Contains x) :
    (gate.band range).Contains (gate.flow x) :=
  ⟨gate.flow_monotone inside.1, gate.flow_monotone inside.2⟩

structure Support where
  registration : SourceIndex
  boundaryPlan : SourceIndex
  boundaryModel : SourceIndex
  boundaryForcing : SourceIndex
  boundaryWitness : SourceIndex
  waterBudgetWitness : SourceIndex
  mesh : SourceIndex
  targetMap : SourceIndex
  clock : SourceIndex
  verticalDatum : SourceIndex
  inland : SourceIndex
  coast : SourceIndex
  outfall : String
  start : ℚ
  finish : ℚ
  gate : Gate
  deriving DecidableEq

structure Exchange where
  netIntoInland : Band
  netIntoCoast : Band
  grossIntoInland : Band
  grossIntoCoast : Band
  deriving DecidableEq

structure ControlVolume where
  opening : ℚ
  closing : ℚ
  otherNetInward : ℚ
  deriving DecidableEq

def ControlVolume.residual (volume : ControlVolume) (outfallNet : ℚ) : ℚ :=
  volume.closing - volume.opening - outfallNet - volume.otherNetInward

structure Selection where
  support : Support
  coastalStage : Band
  inlandStage : Band
  conductance : Band
  ledger : Exchange
  inlandBalance : ControlVolume
  coastalBalance : ControlVolume
  deriving DecidableEq

def Selection.duration (selected : Selection) : ℚ := selected.support.finish - selected.support.start

def Selection.reconstruct (selected : Selection) : Exchange :=
  let head := selected.coastalStage.sub selected.inlandStage
  let gated := selected.support.gate.band (selected.conductance.conductanceProduct head)
  let signed := gated.scale selected.duration
  ⟨signed, signed.negate, signed.positive, signed.negate.positive⟩

def Selection.Valid (selected : Selection) : Prop :=
  selected.support.start < selected.support.finish ∧ selected.support.inland ≠ selected.support.coast ∧
  0 ≤ selected.conductance.lower ∧ selected.conductance.lower ≤ selected.conductance.upper ∧
  selected.coastalStage.lower ≤ selected.coastalStage.upper ∧ selected.inlandStage.lower ≤ selected.inlandStage.upper ∧
  selected.ledger = selected.reconstruct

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

def Selection.netIntoInland (selected : Selection) (coastal inland k : ℚ) : ℚ :=
  selected.support.gate.flow (k * (coastal - inland)) * selected.duration

theorem Checked.encloses_exchange {selected received : Selection} (checked : Checked selected received)
    {coastal inland k : ℚ} (coastalStage : selected.coastalStage.Contains coastal)
    (inlandStage : selected.inlandStage.Contains inland) (conductance : selected.conductance.Contains k) :
    received.support = selected.support ∧
    let amount := selected.netIntoInland coastal inland k
    received.ledger.netIntoInland.Contains amount ∧ received.ledger.netIntoCoast.Contains (-amount) ∧
      received.ledger.grossIntoInland.Contains (max 0 amount) ∧
      received.ledger.grossIntoCoast.Contains (max 0 (-amount)) := by
  obtain ⟨_, _, conductanceLower, _, _, _, ledger⟩ := checked.valid
  have actualHead := Band.sub_contains coastalStage inlandStage
  have flow := Band.conductance_product_contains conductance actualHead (conductanceLower.trans conductance.1)
  have gated := selected.support.gate.band_contains flow
  have signed := Band.scale_contains gated selected.duration
  rw [checked.original, ledger]
  exact ⟨rfl, signed, Band.negate_contains signed, Band.positive_contains signed,
    Band.positive_contains (Band.negate_contains signed)⟩

/-- The one realized signed volume belongs to both control volumes with
opposite signs. Their external terms retain their original directions. -/
theorem Checked.shared_outfall_cancels {selected received : Selection} (checked : Checked selected received)
    (coastal inland k : ℚ) :
    let amount := selected.netIntoInland coastal inland k
    received.inlandBalance.residual amount +
      received.coastalBalance.residual (-amount) =
    selected.inlandBalance.closing + selected.coastalBalance.closing -
      selected.inlandBalance.opening - selected.coastalBalance.opening -
      selected.inlandBalance.otherNetInward - selected.coastalBalance.otherNetInward := by
  rw [checked.original]
  dsimp only [ControlVolume.residual]
  ring

#print axioms Gate.flow_monotone
#print axioms Band.conductance_product_contains
#print axioms check_accepts
#print axioms Checked.encloses_exchange
#print axioms Checked.shared_outfall_cancels

end GeoLean.Flooding.R02.CoastalOutfall

import GeoLean.Coupling.ReactionConstitutiveBalance

/-! A single-window conserved constituent ledger. The adopted projection
supplies signed stock changes in kg, directed volumes in m³, and original
volume-weighted mean concentration bounds in kg/m³. -/
namespace GeoLean.Minerals.R04.TailingsRelease

open GeoLean.General
open GeoLean.Coupling.ReactionConstitutiveBalance (Band)

def point (mass : ℚ) : Band := ⟨mass, mass⟩

theorem point_contains (mass : ℚ) : (point mass).Contains mass := ⟨le_rfl, le_rfl⟩

structure WaterLoad where
  volume : ℚ
  concentration : Band
  deriving DecidableEq

def WaterLoad.Valid (input : WaterLoad) : Prop :=
  0 ≤ input.volume ∧ 0 ≤ input.concentration.lower ∧ input.concentration.lower ≤ input.concentration.upper

instance (input : WaterLoad) : Decidable input.Valid := by
  unfold WaterLoad.Valid
  infer_instance

def WaterLoad.massRange (input : WaterLoad) : Band :=
  ⟨input.volume * input.concentration.lower, input.volume * input.concentration.upper⟩

theorem WaterLoad.mass_enclosed {input : WaterLoad} {concentration : ℚ}
    (valid : input.Valid) (within : input.concentration.Contains concentration) :
    input.massRange.Contains (input.volume * concentration) :=
  ⟨mul_le_mul_of_nonneg_left within.1 valid.1, mul_le_mul_of_nonneg_left within.2 valid.1⟩

structure Support where
  request : SourceIndex
  protocol : SourceIndex
  model : SourceIndex
  stocks : SourceIndex
  reaction : SourceIndex
  directedTransfer : SourceIndex
  receivingObservation : SourceIndex
  environmentalRelease : SourceIndex
  responseLimit : SourceIndex
  constituent : String
  tailingsBoundary : String
  groundwaterBoundary : String
  startSeconds : ℚ
  finishSeconds : ℚ
  deriving DecidableEq

structure Ledger where
  externalSolidIn : ℚ
  externalTailingsWaterIn : ℚ
  externalGroundwaterIn : ℚ
  solidChange : ℚ
  tailingsWaterChange : ℚ
  groundwaterChange : ℚ
  convertedToMobile : ℚ
  transfer : WaterLoad
  release : WaterLoad
  loadLimit : ℚ
  deriving DecidableEq

def Ledger.GrossInputsValid (ledger : Ledger) : Prop :=
  0 ≤ ledger.externalSolidIn ∧ 0 ≤ ledger.externalTailingsWaterIn ∧
    0 ≤ ledger.externalGroundwaterIn ∧ 0 ≤ ledger.convertedToMobile ∧ 0 ≤ ledger.loadLimit

instance (ledger : Ledger) : Decidable ledger.GrossInputsValid := by
  unfold Ledger.GrossInputsValid
  infer_instance

def Ledger.solidResidual (ledger : Ledger) : ℚ :=
  ledger.externalSolidIn - ledger.convertedToMobile - ledger.solidChange

def Ledger.tailingsResidual (ledger : Ledger) (transfer : ℚ) : ℚ :=
  ledger.externalTailingsWaterIn + ledger.convertedToMobile - ledger.tailingsWaterChange - transfer

def Ledger.groundwaterResidual (ledger : Ledger) (transfer release : ℚ) : ℚ :=
  ledger.externalGroundwaterIn + transfer - ledger.groundwaterChange - release

def Ledger.externalResidual (ledger : Ledger) (release : ℚ) : ℚ :=
  ledger.externalSolidIn + ledger.externalTailingsWaterIn + ledger.externalGroundwaterIn -
    ledger.solidChange - ledger.tailingsWaterChange - ledger.groundwaterChange - release

/-- The constituent converted within the tailings and the shared directed
transfer are internal. The environmental release is outside both volumes. -/
theorem Ledger.internal_cancels (ledger : Ledger) (transfer release : ℚ) :
    ledger.externalResidual release =
      ledger.solidResidual + ledger.tailingsResidual transfer + ledger.groundwaterResidual transfer release := by
  unfold externalResidual solidResidual tailingsResidual groundwaterResidual
  ring

structure Selection where
  version : String
  support : Support
  ledger : Ledger
  deriving DecidableEq

def Selection.Valid (selected : Selection) : Prop :=
  selected.version = "geolean-minerals-r04-tailings-release/1" ∧
    selected.support.tailingsBoundary ≠ selected.support.groundwaterBoundary ∧
    selected.support.directedTransfer ≠ selected.support.environmentalRelease ∧
    selected.support.startSeconds < selected.support.finishSeconds ∧
    selected.ledger.GrossInputsValid ∧ selected.ledger.transfer.Valid ∧ selected.ledger.release.Valid

instance (selected : Selection) : Decidable selected.Valid := by
  unfold Selection.Valid
  infer_instance

inductive Decision where
  | meets
  | exceeds
  | unresolved
  deriving DecidableEq, Repr

def assess (range : Band) (limit : ℚ) : Decision :=
  if range.upper ≤ limit then .meets else if limit < range.lower then .exceeds else .unresolved

def Decision.Sound (decision : Decision) (actual limit : ℚ) : Prop :=
  match decision with
  | .meets => actual ≤ limit
  | .exceeds => limit < actual
  | .unresolved => True

theorem assess_sound {range : Band} {limit actual : ℚ} (within : range.Contains actual) :
    (assess range limit).Sound actual limit := by
  unfold assess
  split
  · rename_i meets
    exact within.2.trans meets
  · split
    · rename_i exceeds
      exact lt_of_lt_of_le exceeds within.1
    · trivial

structure Report where
  solidResidual : ℚ
  tailingsResidual : Band
  groundwaterResidual : Band
  externalResidual : Band
  environmentalLoad : Band
  response : Decision
  deriving DecidableEq

private def negateRange (range : Band) : Band := ⟨-range.upper, -range.lower⟩

def calculate (ledger : Ledger) : Report :=
  let transfer := ledger.transfer.massRange
  let release := ledger.release.massRange
  ⟨ledger.solidResidual,
    (point (ledger.tailingsResidual 0)).sub transfer,
    ((point (ledger.groundwaterResidual 0 0)).sub release).sub (negateRange transfer),
    (point (ledger.externalResidual 0)).sub release,
    release, assess release ledger.loadLimit⟩

def accepts (selected submitted : Selection) (report : Report) : Bool :=
  decide (submitted = selected ∧ selected.Valid ∧ report = calculate selected.ledger)

private theorem neg_enclosed {range : Band} {value : ℚ} (within : range.Contains value) :
    (negateRange range).Contains (-value) :=
  ⟨neg_le_neg within.2, neg_le_neg within.1⟩

/-- Checked residuals and the decision share one release original and
one routed mass. Feasible balance cannot override the independent limit. -/
theorem checked_accounting {selected submitted : Selection} {report : Report}
    (accepted : accepts selected submitted report = true)
    {routedConcentration releasedConcentration : ℚ}
    (routed : selected.ledger.transfer.concentration.Contains routedConcentration)
    (released : selected.ledger.release.concentration.Contains releasedConcentration) :
    let ledger := selected.ledger
    let transfer := ledger.transfer.volume * routedConcentration
    let release := ledger.release.volume * releasedConcentration
    submitted = selected ∧ report.solidResidual = ledger.solidResidual ∧
      report.tailingsResidual.Contains (ledger.tailingsResidual transfer) ∧
      report.groundwaterResidual.Contains (ledger.groundwaterResidual transfer release) ∧
      report.externalResidual.Contains
        (ledger.solidResidual + ledger.tailingsResidual transfer + ledger.groundwaterResidual transfer release) ∧
      report.environmentalLoad.Contains release ∧ report.response.Sound release ledger.loadLimit := by
  obtain ⟨same, valid, rfl⟩ := of_decide_eq_true accepted
  dsimp
  have inTransfer := WaterLoad.mass_enclosed valid.2.2.2.2.2.1 routed
  have inRelease := WaterLoad.mass_enclosed valid.2.2.2.2.2.2 released
  refine ⟨same, rfl, ?_, ?_, ?_, inRelease, assess_sound inRelease⟩
  · simpa [calculate, Ledger.tailingsResidual] using
      Band.sub_contains (point_contains (selected.ledger.tailingsResidual 0)) inTransfer
  · have localBalance := Band.sub_contains
      (Band.sub_contains (point_contains (selected.ledger.groundwaterResidual 0 0)) inRelease)
      (neg_enclosed inTransfer)
    convert localBalance using 1
    unfold Ledger.groundwaterResidual
    ring
  · rw [← Ledger.internal_cancels]
    simpa [calculate, Ledger.externalResidual] using
      Band.sub_contains (point_contains (selected.ledger.externalResidual 0)) inRelease

end GeoLean.Minerals.R04.TailingsRelease

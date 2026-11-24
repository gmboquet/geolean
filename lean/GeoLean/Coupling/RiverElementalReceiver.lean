import GeoLean.General.ScientificTypes

/-! Elemental receiver accounting on one registered river arrival. The exact
route and measured environmental quantities are supplied by the adopter. -/
namespace GeoLean.Coupling.RiverElementalReceiver

open GeoLean.General

inductive Element where
  | nitrogen
  | phosphorus
  deriving DecidableEq

structure Support where
  route : SourceIndex
  transferRequest : SourceIndex
  transferReport : SourceIndex
  receiverInput : SourceIndex
  budgetRequest : SourceIndex
  configuration : SourceIndex
  output : SourceIndex
  lineage : String
  epoch : String
  element : Element
  sourceStart : ℚ
  sourceFinish : ℚ
  travelTime : ℚ
  deriving DecidableEq

structure Arrival where
  start : ℚ
  finish : ℚ
  dissolved : ℚ
  particulate : ℚ
  deriving DecidableEq

structure Phase where
  openingColumn : ℚ
  openingBed : ℚ
  closingColumn : ℚ
  closingBed : ℚ
  delivered : ℚ
  exported : ℚ
  deposited : ℚ
  recycled : ℚ
  buried : ℚ
  deriving DecidableEq

def Phase.columnResidual (phase : Phase) (outgoing incoming : ℚ) : ℚ :=
  phase.closingColumn + phase.exported + phase.deposited + outgoing -
    phase.openingColumn - phase.delivered - phase.recycled - incoming

def Phase.bedResidual (phase : Phase) : ℚ :=
  phase.closingBed + phase.recycled + phase.buried - phase.openingBed - phase.deposited

structure Step where
  start : ℚ
  finish : ℚ
  dissolved : Phase
  particulate : Phase
  toParticulate : ℚ
  toDissolved : ℚ
  deriving DecidableEq

def Step.opening (step : Step) : ℚ :=
  step.dissolved.openingColumn + step.dissolved.openingBed +
    step.particulate.openingColumn + step.particulate.openingBed

def Step.closing (step : Step) : ℚ :=
  step.dissolved.closingColumn + step.dissolved.closingBed +
    step.particulate.closingColumn + step.particulate.closingBed

def Step.arrivals (step : Step) : ℚ := step.dissolved.delivered + step.particulate.delivered

def Step.exports (step : Step) : ℚ := step.dissolved.exported + step.particulate.exported

def Step.burial (step : Step) : ℚ := step.dissolved.buried + step.particulate.buried

def Step.elementResidual (step : Step) : ℚ :=
  step.closing + step.exports + step.burial - step.opening - step.arrivals

/-- Deposition, recycling and two directed phase transfers use the same original
flux on either side of each internal exchange. -/
theorem Step.internal_exchange_cancels (step : Step) :
    step.dissolved.columnResidual step.toParticulate step.toDissolved + step.dissolved.bedResidual +
      step.particulate.columnResidual step.toDissolved step.toParticulate + step.particulate.bedResidual =
    step.elementResidual := by
  unfold Phase.columnResidual Phase.bedResidual elementResidual opening closing arrivals exports burial
  ring

structure Band where
  lower : ℚ
  upper : ℚ

def Band.Contains (band : Band) (value : ℚ) : Prop := band.lower ≤ value ∧ value ≤ band.upper

/-- The enclosing quantities apply simultaneously on the same receiving window. -/
theorem Step.element_residual_enclosed (step : Step) (opening closing arrivals exports burial : Band)
    (old : opening.Contains step.opening) (new : closing.Contains step.closing)
    (river : arrivals.Contains step.arrivals) (outlet : exports.Contains step.exports)
    (sink : burial.Contains step.burial) :
    (⟨closing.lower + exports.lower + burial.lower - opening.upper - arrivals.upper,
      closing.upper + exports.upper + burial.upper - opening.lower - arrivals.lower⟩ : Band).Contains
      step.elementResidual := by
  constructor
  · unfold elementResidual
    linarith [old.2, new.1, river.2, outlet.1, sink.1]
  · unfold elementResidual
    linarith [old.1, new.2, river.1, outlet.2, sink.2]

structure Selection where
  support : Support
  arrival : Arrival
  step : Step
  dissolvedTolerance : ℚ
  particulateTolerance : ℚ
  deriving DecidableEq

def Selection.Valid (selected : Selection) : Prop :=
  selected.support.sourceStart < selected.support.sourceFinish ∧ 0 ≤ selected.support.travelTime ∧
  selected.arrival.start = selected.support.sourceStart + selected.support.travelTime ∧
  selected.arrival.finish = selected.support.sourceFinish + selected.support.travelTime ∧
  selected.step.start = selected.arrival.start ∧ selected.step.finish = selected.arrival.finish ∧
  selected.step.dissolved.delivered = selected.arrival.dissolved ∧
  selected.step.particulate.delivered = selected.arrival.particulate ∧
  0 ≤ selected.arrival.dissolved ∧ 0 ≤ selected.arrival.particulate ∧
  0 ≤ selected.step.toParticulate ∧ 0 ≤ selected.step.toDissolved ∧
  0 ≤ selected.dissolvedTolerance ∧ 0 ≤ selected.particulateTolerance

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

theorem Checked.retains_arrival_budget {selected received : Selection} (checked : Checked selected received) :
    received.support = selected.support ∧ received.arrival = selected.arrival ∧
    selected.step.arrivals = selected.arrival.dissolved + selected.arrival.particulate ∧
    selected.step.dissolved.columnResidual selected.step.toParticulate selected.step.toDissolved +
      selected.step.dissolved.bedResidual +
      selected.step.particulate.columnResidual selected.step.toDissolved selected.step.toParticulate +
      selected.step.particulate.bedResidual = selected.step.elementResidual := by
  obtain ⟨_, _, _, _, _, _, dissolved, particulate, _⟩ := checked.valid
  refine ⟨congrArg Selection.support checked.original, congrArg Selection.arrival checked.original, ?_, ?_⟩
  · exact congrArg₂ (· + ·) dissolved particulate
  · exact selected.step.internal_exchange_cancels

def Selection.LocalWithin (s : Selection) : Prop :=
  |s.step.dissolved.columnResidual s.step.toParticulate s.step.toDissolved| ≤ s.dissolvedTolerance ∧
    |s.step.dissolved.bedResidual| ≤ s.dissolvedTolerance ∧
    |s.step.particulate.columnResidual s.step.toDissolved s.step.toParticulate| ≤ s.particulateTolerance ∧
    |s.step.particulate.bedResidual| ≤ s.particulateTolerance

def Selection.localPass (s : Selection) : Bool :=
  haveI : Decidable s.LocalWithin := by unfold Selection.LocalWithin; infer_instance
  decide s.LocalWithin

theorem Selection.local_pass_iff (s : Selection) : s.localPass = true ↔ s.LocalWithin := by
  simp [localPass]

#print axioms Step.internal_exchange_cancels
#print axioms Step.element_residual_enclosed
#print axioms check_accepts
#print axioms Checked.retains_arrival_budget
#print axioms Selection.local_pass_iff

end GeoLean.Coupling.RiverElementalReceiver

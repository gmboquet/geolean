import GeoLean.Dynamics.CoupledExchangeHistory

/-! Signed stage equations underlying the finite coupled exchange bounds. -/
namespace GeoLean.Dynamics.CoupledExchangeStage

open CoupledExchangeHistory

/-- The signed next-state error adds the two inherited state errors, the
solver defect against the value actually consumed, and the interface defect. -/
theorem signed_error (point : Checkpoint) (stage : Stage) (i : Fin 2) :
    let model := stage.model
    let next := point.advance stage
    next.candidate i - next.reference i =
      model.persistence i * (point.candidate i - point.reference i) +
      model.coupling i * (point.candidate (peer i) - point.reference (peer i)) +
      (stage.observed.after i - model.update point.candidate stage.observed.received i) +
      model.coupling i * (stage.observed.received i - point.candidate (peer i)) := by
  dsimp [Checkpoint.advance, Model.exact, Model.update]
  ring

/-- The certified recurrence retains the independently selected signed row,
the observed next state, and the two distinct additions to the error channels. -/
theorem channels (point : Checkpoint) (stage : Stage) (i : Fin 2) :
    let model := stage.model
    let next := point.advance stage
    next.reference i = model.persistence i * point.reference i +
      model.coupling i * point.reference (peer i) + model.forcing i ∧
    next.candidate i = stage.observed.after i ∧
    next.channels.initial i = model.amplify point.channels.initial i ∧
    next.channels.solver i - model.amplify point.channels.solver i =
      |stage.observed.after i - model.update point.candidate stage.observed.received i| ∧
    next.channels.interface i - model.amplify point.channels.interface i =
      |model.coupling i * (stage.observed.received i - point.candidate (peer i))| := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · simp [Checkpoint.advance, Channels.advance, Model.residual]
  · simp [Checkpoint.advance, Channels.advance, Model.mismatch, abs_mul]

#print axioms signed_error
#print axioms channels

end GeoLean.Dynamics.CoupledExchangeStage

import GeoLean.General.ScientificTypes

/-! Exact finite coupled affine updates with independently recorded interface inputs. -/
namespace GeoLean.Dynamics.CoupledExchangeHistory

abbrev State := Fin 2 → ℚ

def peer (direction : Fin 2) : Fin 2 := direction + 1

structure Model where
  persistence : State
  coupling : State
  forcing : State
  deriving DecidableEq

/-- Each row consumes the value actually delivered by the opposite component. -/
def Model.update (model : Model) (before received : State) : State :=
  fun i => model.persistence i * before i + model.coupling i * received i + model.forcing i

/-- The reference update uses the exact previous state across both interfaces. -/
def Model.exact (model : Model) (before : State) : State :=
  model.update before (fun i => before (peer i))

theorem Model.exact_iff (model : Model) (before after : State) :
    (∀ i, after i = model.persistence i * before i + model.coupling i * before (peer i) +
      model.forcing i) ↔ after = model.exact before :=
  ⟨fun equations => funext equations, fun equal i => congrFun equal i⟩

def Model.amplify (model : Model) (radius : State) : State :=
  fun i => |model.persistence i| * radius i + |model.coupling i| * radius (peer i)

def Model.residual (model : Model) (before received after : State) : State :=
  fun i => |after i - model.update before received i|

def Model.mismatch (model : Model) (before received : State) : State :=
  fun i => |model.coupling i| * |received i - before (peer i)|

theorem Model.amplify_mono (model : Model) {first second : State}
    (ordered : ∀ i, first i ≤ second i) (i : Fin 2) :
    model.amplify first i ≤ model.amplify second i :=
  add_le_add (mul_le_mul_of_nonneg_left (ordered i) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (ordered (peer i)) (abs_nonneg _))

/-- The residual is measured against the actual possibly stale input. The
interface discrepancy is evaluated separately before amplification. -/
theorem Model.step_bound (model : Model) (reference before received after : State)
    {radius : State} (initial : ∀ i, |before i - reference i| ≤ radius i) (i : Fin 2) :
    |after i - model.exact reference i| ≤
      model.amplify radius i + model.residual before received after i + model.mismatch before received i := by
  have decompose : after i - model.exact reference i =
      (model.persistence i * (before i - reference i) +
        model.coupling i * (before (peer i) - reference (peer i))) +
      (after i - model.update before received i) +
      model.coupling i * (received i - before (peer i)) := by
    unfold Model.exact Model.update
    ring
  have propagated : |model.persistence i * (before i - reference i) +
      model.coupling i * (before (peer i) - reference (peer i))| ≤ model.amplify radius i := by
    apply (abs_add_le _ _).trans
    simp only [abs_mul]
    exact model.amplify_mono initial i
  rw [decompose]
  exact (abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add_right propagated _)) (by rw [abs_mul]; rfl))

structure Observation where
  received : State
  after : State
  deriving DecidableEq

structure Channels where
  initial : State
  solver : State
  interface : State
  deriving DecidableEq

def Channels.total (channels : Channels) : State :=
  fun i => channels.initial i + channels.solver i + channels.interface i

def Channels.Nonnegative (channels : Channels) : Prop :=
  (∀ i, 0 ≤ channels.initial i) ∧ (∀ i, 0 ≤ channels.solver i) ∧ (∀ i, 0 ≤ channels.interface i)

/-- Measure the initial discrepancy from the two selected initial states. -/
def Channels.start (reference candidate : State) : Channels :=
  ⟨fun i => |candidate i - reference i|, fun _ => 0, fun _ => 0⟩

def Channels.advance (channels : Channels) (model : Model) (before : State)
    (observed : Observation) : Channels :=
  ⟨model.amplify channels.initial,
    fun i => model.amplify channels.solver i + model.residual before observed.received observed.after i,
    fun i => model.amplify channels.interface i + model.mismatch before observed.received i⟩

theorem Channels.start_nonnegative (reference candidate : State) :
    (Channels.start reference candidate).Nonnegative :=
  ⟨fun _ => abs_nonneg _, fun _ => le_rfl, fun _ => le_rfl⟩

theorem Channels.advance_nonnegative {channels : Channels} (nonnegative : channels.Nonnegative)
    (model : Model) (before : State) (observed : Observation) :
    (channels.advance model before observed).Nonnegative := by
  have propagated {radius : State} (valid : ∀ i, 0 ≤ radius i) (i : Fin 2) :
      0 ≤ model.amplify radius i :=
    add_nonneg (mul_nonneg (abs_nonneg _) (valid i)) (mul_nonneg (abs_nonneg _) (valid (peer i)))
  exact ⟨propagated nonnegative.1,
    fun i => add_nonneg (propagated nonnegative.2.1 i) (abs_nonneg _),
    fun i => add_nonneg (propagated nonnegative.2.2 i) (mul_nonneg (abs_nonneg _) (abs_nonneg _))⟩

theorem Channels.advance_sound (channels : Channels) (model : Model) (reference before : State)
    (observed : Observation) (incoming : ∀ i, |before i - reference i| ≤ channels.total i)
    (i : Fin 2) :
    |observed.after i - model.exact reference i| ≤ (channels.advance model before observed).total i := by
  apply (model.step_bound reference before observed.received observed.after incoming i).trans
  apply le_of_eq
  simp only [Channels.total, Channels.advance, Model.amplify]
  ring

#print axioms Model.exact_iff
#print axioms Model.amplify_mono
#print axioms Model.step_bound
#print axioms Channels.start_nonnegative
#print axioms Channels.advance_nonnegative
#print axioms Channels.advance_sound

end GeoLean.Dynamics.CoupledExchangeHistory

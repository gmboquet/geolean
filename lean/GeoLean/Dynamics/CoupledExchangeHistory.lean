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

#print axioms Model.exact_iff
#print axioms Model.amplify_mono
#print axioms Model.step_bound

end GeoLean.Dynamics.CoupledExchangeHistory

import GeoLean.Coupling.WaterCarbonFeedbackRunContinuation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.ODE.PicardLindelof

/-! Solve a bounded extension on the requested horizon. The checked tubes
keep that solution inside the original box, where the two fields agree. -/
namespace GeoLean.Coupling.WaterCarbonFeedbackExistence

open GeoLean.Coupling.WaterCarbonFeedbackComparison (component scale scale_pos)
open GeoLean.Coupling.WaterCarbonFeedbackContinuation (StrictInside)
open GeoLean.Coupling.WaterCarbonFeedbackDynamics (Model Term)
open GeoLean.Coupling.WaterCarbonFeedbackRunContinuation
  (PathSpec EquationOnHorizon HorizonEnclosure enclose_horizon registered_enclosed)
open GeoLean.Coupling.WaterCarbonFeedbackRuns (Point RealPoint Registered Role EndpointError)
open GeoLean.Coupling.WaterCarbonFeedbackStability (Checked)
open GeoLean.Coupling.WaterCarbonFeedbackTransport (Sound transport transport_sound)
open Set
open scoped NNReal

noncomputable section

private def clamp (model : Model) (point : RealPoint) : RealPoint :=
  (max (model.water.domain.1 : ℝ) (min (model.water.domain.2 : ℝ) point.1),
    max (model.carbon.domain.1 : ℝ) (min (model.carbon.domain.2 : ℝ) point.2))

def clampedField (model : Model) (point : RealPoint) : RealPoint := model.rhsReal (clamp model point)

theorem clampedField_eq {model : Model} {point : RealPoint} (inside : model.inDomain point) :
    clampedField model point = model.rhsReal point := by
  have same : clamp model point = point := by
    apply Prod.ext
    · simp only [clamp, min_eq_right inside.1.2, max_eq_right inside.1.1]
    · simp only [clamp, min_eq_right inside.2.2, max_eq_right inside.2.1]
  simp only [clampedField, same]

private theorem clamp_lipschitz (model : Model) : LipschitzWith 1 (clamp model) := by
  have water : LipschitzWith 1 (fun p : RealPoint => max (model.water.domain.1 : ℝ) (min (model.water.domain.2 : ℝ) p.1)) :=
    (LipschitzWith.prod_fst.const_min _).const_max _
  have carbon : LipschitzWith 1 (fun p : RealPoint => max (model.carbon.domain.1 : ℝ) (min (model.carbon.domain.2 : ℝ) p.2)) :=
    (LipschitzWith.prod_snd.const_min _).const_max _
  simpa only [max_self] using water.prodMk carbon

private theorem polynomial_smooth (terms : List Term) :
    ContDiff ℝ 1 (fun point : RealPoint => (terms.map (·.evalReal point)).sum) := by
  induction terms with
  | nil => exact contDiff_const
  | cons term rest ih =>
    have water : ContDiff ℝ 1 (fun point : RealPoint => point.1 ^ term.waterPower) := contDiff_fst.pow _
    have carbon : ContDiff ℝ 1 (fun point : RealPoint => point.2 ^ term.carbonPower) := contDiff_snd.pow _
    exact (((contDiff_const (c := (term.coefficient : ℝ))).mul water).mul carbon).add ih

theorem clampedField_bounded_lipschitz {model : Model} (stability : Checked model) :
    ∃ L K : ℝ≥0, (∀ point, ‖clampedField model point‖ ≤ (L : ℝ)) ∧ LipschitzWith K (clampedField model) := by
  let box : Set RealPoint := Icc (model.water.domain.1 : ℝ) (model.water.domain.2 : ℝ) ×ˢ
    Icc (model.carbon.domain.1 : ℝ) (model.carbon.domain.2 : ℝ)
  have compact : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have convex : Convex ℝ box := (convex_Icc _ _).prod (convex_Icc _ _)
  have clampMem (point : RealPoint) : clamp model point ∈ box := by
    have w : (model.water.domain.1 : ℝ) ≤ model.water.domain.2 := Rat.cast_le.mpr stability.waterBox.2.le
    have c : (model.carbon.domain.1 : ℝ) ≤ model.carbon.domain.2 := Rat.cast_le.mpr stability.carbonBox.2.le
    exact ⟨⟨le_max_left _ _, max_le w (min_le_left _ _)⟩, ⟨le_max_left _ _, max_le c (min_le_left _ _)⟩⟩
  have smooth : ContDiff ℝ 1 model.rhsReal :=
    (polynomial_smooth model.waterTerms).prodMk (polynomial_smooth model.carbonTerms)
  obtain ⟨L, fieldBound⟩ := compact.exists_bound_of_continuousOn smooth.continuous.continuousOn
  obtain ⟨K, derivativeBound⟩ := compact.exists_bound_of_continuousOn (smooth.continuous_fderiv le_rfl).continuousOn
  have onBox : LipschitzOnWith K.toNNReal model.rhsReal box :=
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le (fun point _ => smooth.differentiable le_rfl point)
      (fun point member => by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal']
        exact (derivativeBound point member).trans (le_max_left _ _)) convex
  refine ⟨L.toNNReal, K.toNNReal, ?_, ?_⟩
  · intro point
    rw [Real.coe_toNNReal']
    exact (fieldBound (clamp model point) (clampMem point)).trans (le_max_left _ _)
  · intro x y
    exact (onBox (clampMem x) (clampMem y)).trans
      (mul_right_mono (by simpa only [ENNReal.coe_one, one_mul] using clamp_lipschitz model x y))

private theorem bounded_ivp (field : RealPoint → RealPoint) {L K : ℝ≥0}
    (bounded : ∀ point, ‖field point‖ ≤ (L : ℝ)) (lipschitz : LipschitzWith K field)
    (start finish : ℝ) (ordered : start ≤ finish) (initial : RealPoint) :
    ∃ path : ℝ → RealPoint, path start = initial ∧
      ∀ time ∈ Icc start finish, HasDerivAt path (field (path time)) time := by
  let left := start - 1
  let right := finish + 1
  have leftOfStart : left < start := by dsimp [left]; linarith
  have finishBeforeRight : finish < right := by dsimp [right]; linarith
  let origin : Icc left right := ⟨start, leftOfStart.le, ordered.trans finishBeforeRight.le⟩
  let reach : ℝ≥0 := ⟨max (right - start) (start - left),
    (sub_nonneg.mpr leftOfStart.le).trans (le_max_right _ _)⟩
  have admissible : IsPicardLindelof (fun _ => field) origin initial (L * reach) 0 L K :=
    IsPicardLindelof.of_time_independent (fun point _ => bounded point) lipschitz.lipschitzOnWith (by
      change (L : ℝ) * (reach : ℝ) ≤ ((L * reach : ℝ≥0) : ℝ) - (0 : ℝ)
      simp)
  obtain ⟨path, exactInitial, solves⟩ := admissible.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨path, exactInitial, ?_⟩
  intro time inside
  have after : left < time := leftOfStart.trans_le inside.1
  have before : time < right := inside.2.trans_lt finishBeforeRight
  exact (solves time ⟨after.le, before.le⟩).hasDerivAt (Icc_mem_nhds after before)

theorem solve_horizon {model : Model} (stability : Checked model)
    {rows result horizon opening terminal} (spec : PathSpec rows horizon opening terminal)
    (traced : Sound model rows 0 result) (complete : result.stop = .complete) :
    ∃ path : ℝ → RealPoint, path (horizon.1 : ℝ) = Point.real opening ∧
      (∀ t ∈ Icc (horizon.1 : ℝ) (horizon.2 : ℝ), HasDerivAt path (model.rhsReal (path t)) t) ∧
      HorizonEnclosure model path rows result horizon terminal := by
  obtain ⟨_, _, bounded, lipschitz⟩ := clampedField_bounded_lipschitz stability
  let start : ℝ := horizon.1
  let finish : ℝ := horizon.2
  obtain ⟨path, initial, solves⟩ := bounded_ivp (clampedField model) bounded lipschitz
    start (max start finish) (le_max_left _ _) (Point.real opening)
  have ambient (t : ℝ) (inside : t ∈ Icc start finish) : HasDerivAt path (clampedField model (path t)) t :=
    solves t ⟨inside.1, inside.2.trans (le_max_right _ _)⟩
  have equation : EquationOnHorizon model path horizon := by
    refine ⟨fun t h => (ambient t h).continuousAt.continuousWithinAt, ?_⟩
    intro t h inBox
    simpa only [clampedField_eq inBox] using (ambient t ⟨h.1, h.2.le⟩).hasDerivWithinAt (s := Ioi t)
  have enclosed := enclose_horizon stability path spec traced complete equation initial
  refine ⟨path, initial, ?_, enclosed⟩
  intro t h
  simpa only [clampedField_eq (enclosed.interior t h).inside] using ambient t h

theorem solve_registered {water carbon original} (registered : Registered water carbon original)
    (stability : Checked registered.model) (role : Role) (complete : (transport registered role).stop = .complete) :
    ∃ path : ℝ → RealPoint, registered.Solution role path ∧
      HorizonEnclosure registered.model path (registered.paths role) (transport registered role)
        (registered.run role).horizon (registered.run role).terminal := by
  obtain ⟨linked, ordered, starts, finishes⟩ := registered.path_covers role
  obtain ⟨path, exactInitial, derivative, enclosed⟩ := solve_horizon stability ⟨linked, ordered, starts, finishes⟩
    (transport_sound registered stability role) complete
  refine ⟨path, ⟨?_, exactInitial, ?_, ?_⟩, enclosed⟩
  · exact fun t h => (derivative t h).continuousAt.continuousWithinAt
  · exact fun t h => (enclosed.interior t h).inside
  · exact fun t h => (derivative t ⟨h.1, h.2.le⟩).hasDerivWithinAt

/-- The certified terminal radius is the exact one in the completed transport.
The bound applies to every solution of the original registered problem. -/
def endpoint_of_complete {water carbon original} (registered : Registered water carbon original)
    (stability : Checked registered.model) (role : Role) (complete : (transport registered role).stop = .complete) :
    {error : EndpointError registered role // (transport registered role).finalRadius = some error.weighted} := by
  let evidence := solve_registered registered stability role complete
  let path := Classical.choose evidence
  have selected := Classical.choose_spec evidence
  let radius := Classical.choose selected.2.terminalError
  have retained := Classical.choose_spec selected.2.terminalError
  have chosen : (transport registered role).finalRadius = some radius := retained.1
  have nonnegative : 0 ≤ radius := by
    have product := (abs_nonneg _).trans (retained.2 .water)
    exact Rat.cast_nonneg.mp (nonneg_of_mul_nonneg_right product (scale_pos stability .water))
  refine ⟨⟨radius, nonnegative, ⟨path, selected.1⟩, ?_⟩, chosen⟩
  intro other solution
  have equation : EquationOnHorizon registered.model other (registered.run role).horizon :=
    ⟨solution.1, fun t h _ => (solution.2.2.2 t h).mono Ioi_subset_Ici_self⟩
  have enclosure := registered_enclosed registered stability role other complete equation solution.2.1
  obtain ⟨otherRadius, measured, bounded⟩ := enclosure.terminalError
  have same : otherRadius = radius := Option.some.inj (measured.symm.trans chosen)
  rw [same] at bounded
  exact ⟨by simpa only [component, scale, Prod.fst_sub, Point.real, Rat.cast_mul, mul_comm] using bounded .water,
    by simpa only [component, scale, Prod.snd_sub, Point.real, Rat.cast_mul, mul_comm] using bounded .carbon⟩

end
end GeoLean.Coupling.WaterCarbonFeedbackExistence

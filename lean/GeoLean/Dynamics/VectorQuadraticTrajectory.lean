import GeoLean.Nonlinear.LotkaVolterraGronwall
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall

/-! Continuous comparison of the retained coupled explicit-midpoint stages. -/
namespace GeoLean.Dynamics.VectorQuadraticTrajectory

open Set GeoLean.Nonlinear

abbrev State := Fin 2 → ℝ

structure Segment where
  start : ℝ
  finish : ℝ
  initial : State
  terminal : State

noncomputable def Segment.slope (s : Segment) : State :=
  fun i => (s.terminal i - s.initial i) / (s.finish - s.start)

noncomputable def Segment.at (s : Segment) (t : ℝ) : State :=
  fun i => s.initial i + (t - s.start) * s.slope i

@[simp] theorem Segment.at_start (s : Segment) : s.at s.start = s.initial := by
  funext i
  simp [Segment.at]

theorem Segment.at_finish (s : Segment) (ordered : s.start < s.finish) :
    s.at s.finish = s.terminal := by
  funext i
  simp only [Segment.at, Segment.slope, mul_div_cancel₀ _ (sub_ne_zero.mpr ordered.ne')]
  ring

theorem Segment.at_eq_interpolant (s : Segment) (t : ℝ) :
    s.at t = fun i => stageInterpolant (s.initial i) (s.terminal i)
      ((t - s.start) / (s.finish - s.start)) := by
  funext i
  simp only [Segment.at, Segment.slope, stageInterpolant, div_eq_mul_inv]
  ring

theorem Segment.hasDerivAt (s : Segment) (t : ℝ) :
    HasDerivAt s.at s.slope t := by
  refine hasDerivAt_pi.mpr fun i => ?_
  simpa [Segment.at] using
    (((hasDerivAt_id t).sub_const s.start).mul_const (s.slope i)).const_add (s.initial i)

structure FollowsModel (solution : ℝ → State) (start finish : ℝ) : Prop where
  continuous : ContinuousOn solution (Icc start finish)
  stays_in_box : ∀ t ∈ Icc start finish, inLotkaVolterraBox (solution t)
  equation : ∀ t ∈ Ico start finish,
    HasDerivWithinAt solution (lotkaVolterraField (solution t)) (Ici t) t

theorem box_lipschitz : LipschitzOnWith 3 lotkaVolterraField {x | inLotkaVolterraBox x} := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  simp only [dist_eq_norm, NNReal.coe_ofNat]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  apply (lotka_volterra_box_lipschitz_components x y hx hy i).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have coordinate (j : Fin 2) : |x j - y j| ≤ ‖x - y‖ := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using
      (pi_norm_le_iff_of_nonneg (norm_nonneg (x - y))).mp le_rfl j
  exact max_le (coordinate 0) (coordinate 1)

theorem Segment.in_box (s : Segment) (ordered : s.start < s.finish)
    (initial : inLotkaVolterraBox s.initial) (terminal : inLotkaVolterraBox s.terminal)
    {t : ℝ} (time : t ∈ Icc s.start s.finish) : inLotkaVolterraBox (s.at t) := by
  let phase := (t - s.start) / (s.finish - s.start)
  have phase_nonnegative : 0 ≤ phase :=
    div_nonneg (sub_nonneg.mpr time.1) (sub_nonneg.mpr ordered.le)
  have phase_le : phase ≤ 1 :=
    (div_le_one (sub_pos.mpr ordered)).mpr (sub_le_sub_right time.2 _)
  have convex_bounds {a b : ℝ} (a0 : 0 ≤ a) (a2 : a ≤ 2) (b0 : 0 ≤ b) (b2 : b ≤ 2) :
      0 ≤ stageInterpolant a b phase ∧ stageInterpolant a b phase ≤ 2 := by
    unfold stageInterpolant
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr phase_le) a0) (mul_nonneg phase_nonnegative b0)
    · calc
        _ ≤ (1 - phase) * 2 + phase * 2 :=
          add_le_add (mul_le_mul_of_nonneg_left a2 (sub_nonneg.mpr phase_le))
            (mul_le_mul_of_nonneg_left b2 phase_nonnegative)
        _ = 2 := by ring
  rw [s.at_eq_interpolant t]
  obtain ⟨init0, init0Upper, init1, init1Upper⟩ := initial
  obtain ⟨last0, last0Upper, last1, last1Upper⟩ := terminal
  obtain ⟨firstLower, firstUpper⟩ := convex_bounds init0 init0Upper last0 last0Upper
  obtain ⟨secondLower, secondUpper⟩ := convex_bounds init1 init1Upper last1 last1Upper
  exact ⟨firstLower, firstUpper, secondLower, secondUpper⟩

/-- The actual affine segment has derivative-minus-field residual equal to the
coupled quadratic stage defect throughout the clock interval. -/
theorem Segment.error_bound (s : Segment) (ordered : s.start < s.finish)
    (initial : inLotkaVolterraBox s.initial) (terminal : inLotkaVolterraBox s.terminal)
    {defect incoming : ℝ} (defect_nonnegative : 0 ≤ defect)
    (residual : ∀ tau ∈ Icc (0 : ℝ) 1, ∀ i,
      |vectorQuadraticStageDefect lotkaVolterraField s.initial s.terminal
        (s.finish - s.start) tau i| ≤ defect)
    {solution : ℝ → State} (exactSolution : FollowsModel solution s.start s.finish)
    (initial_error : dist s.initial (solution s.start) ≤ incoming)
    {t : ℝ} (time : t ∈ Icc s.start s.finish) :
    dist (s.at t) (solution t) ≤ gronwallBound incoming 3 defect (t - s.start) := by
  have defect_bound (u : ℝ) (hu : u ∈ Ico s.start s.finish) :
      dist s.slope (lotkaVolterraField (s.at u)) ≤ defect := by
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg defect_nonnegative]
    intro i
    rw [Pi.sub_apply, Real.norm_eq_abs, s.at_eq_interpolant u]
    have in_phase : (u - s.start) / (s.finish - s.start) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr ordered.le),
       (div_le_one (sub_pos.mpr ordered)).mpr (sub_le_sub_right hu.2.le _)⟩
    exact residual _ in_phase i
  have estimate := dist_le_of_approx_trajectories_ODE_of_mem (K := 3)
    (v := fun _ => lotkaVolterraField) (s := fun _ => {x | inLotkaVolterraBox x})
    (f := s.at) (f' := fun _ => s.slope) (g := solution)
    (g' := fun u => lotkaVolterraField (solution u)) (εf := defect) (εg := 0)
    (fun _ _ => box_lipschitz)
    (fun u _ => (s.hasDerivAt u).continuousAt.continuousWithinAt)
    (fun u _ => (s.hasDerivAt u).hasDerivWithinAt)
    defect_bound (fun _ hu => s.in_box ordered initial terminal ⟨hu.1, hu.2.le⟩)
    exactSolution.continuous exactSolution.equation (fun _ _ => by simp)
    (fun _ hu => exactSolution.stays_in_box _ ⟨hu.1, hu.2.le⟩)
    (by simpa only [s.at_start] using initial_error) t time
  simpa using estimate

#print axioms box_lipschitz
#print axioms Segment.at_finish
#print axioms Segment.in_box
#print axioms Segment.error_bound

end GeoLean.Dynamics.VectorQuadraticTrajectory

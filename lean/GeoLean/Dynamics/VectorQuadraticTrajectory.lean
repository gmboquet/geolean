import GeoLean.Dynamics.VectorQuadraticTwoStepSource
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

theorem FollowsModel.restrict {solution : ℝ → State} {start finish a b : ℝ}
    (original : FollowsModel solution start finish) (left : start ≤ a) (right : b ≤ finish) :
    FollowsModel solution a b :=
  ⟨original.continuous.mono (Icc_subset_Icc left right),
    fun t time => original.stays_in_box t ⟨left.trans time.1, time.2.trans right⟩,
    fun t time => original.equation t ⟨left.trans time.1, time.2.trans_le right⟩⟩

structure Segment.Valid (s : Segment) (defect : ℝ) : Prop where
  ordered : s.start < s.finish
  initial_in_box : inLotkaVolterraBox s.initial
  terminal_in_box : inLotkaVolterraBox s.terminal
  residual : ∀ tau ∈ Icc (0 : ℝ) 1, ∀ i,
    |vectorQuadraticStageDefect lotkaVolterraField s.initial s.terminal
      (s.finish - s.start) tau i| ≤ defect

/-- Exact time and state sharing is part of the path indices. -/
inductive CheckedPath (defect : ℝ) : ℝ → State → List Segment → ℝ → State → Prop
  | done (t : ℝ) (state : State) : CheckedPath defect t state [] t state
  | cons {head : Segment} {tail : List Segment} {finish : ℝ} {terminal : State}
      (valid : head.Valid defect)
      (rest : CheckedPath defect head.finish head.terminal tail finish terminal) :
      CheckedPath defect head.start head.initial (head :: tail) finish terminal

theorem CheckedPath.ordered {defect start finish : ℝ} {initial terminal : State}
    {segments : List Segment} (path : CheckedPath defect start initial segments finish terminal) :
    start ≤ finish := by
  induction path with
  | done => exact le_rfl
  | cons valid _ next => exact valid.ordered.le.trans next

theorem CheckedPath.finish_le {defect start finish : ℝ} {initial terminal : State}
    {segments : List Segment} (path : CheckedPath defect start initial segments finish terminal)
    {segment : Segment} (member : segment ∈ segments) : segment.finish ≤ finish := by
  induction path with
  | done => simp at member
  | @cons head tail finish terminal valid rest next =>
    rcases List.mem_cons.mp member with rfl | member
    · exact rest.ordered
    · exact next member

private theorem gronwall_join (incoming defect left right : ℝ) :
    gronwallBound (gronwallBound incoming 3 defect left) 3 defect right =
      gronwallBound incoming 3 defect (left + right) := by
  simp only [gronwallBound_of_K_ne_0 (by norm_num : (3 : ℝ) ≠ 0), mul_add, Real.exp_add]
  ring

theorem CheckedPath.error_bound {defect start finish incoming : ℝ} {solution : ℝ → State}
    {initial terminal : State} {segments : List Segment}
    (path : CheckedPath defect start initial segments finish terminal)
    (defect_nonnegative : 0 ≤ defect)
    (exactSolution : FollowsModel solution start finish)
    (initial_error : dist initial (solution start) ≤ incoming) :
    dist terminal (solution finish) ≤ gronwallBound incoming 3 defect (finish - start) ∧
    ∀ segment ∈ segments, ∀ t ∈ Icc segment.start segment.finish,
      dist (segment.at t) (solution t) ≤ gronwallBound incoming 3 defect (t - start) := by
  induction path generalizing incoming with
  | done =>
    constructor
    · simpa only [sub_self, gronwallBound_x0] using initial_error
    · simp
  | @cons head tail finish terminal valid rest next =>
    have localBound (t : ℝ) (time : t ∈ Icc head.start head.finish) :
        dist (head.at t) (solution t) ≤ gronwallBound incoming 3 defect (t - head.start) :=
      head.error_bound valid.ordered valid.initial_in_box valid.terminal_in_box
        defect_nonnegative valid.residual (exactSolution.restrict le_rfl rest.ordered)
        initial_error time
    have jointBound : dist head.terminal (solution head.finish) ≤
        gronwallBound incoming 3 defect (head.finish - head.start) := by
      rw [← head.at_finish valid.ordered]
      exact localBound _ ⟨valid.ordered.le, le_rfl⟩
    obtain ⟨last, interior⟩ :=
      next (exactSolution.restrict valid.ordered.le le_rfl) jointBound
    have combine (t : ℝ) :
        gronwallBound (gronwallBound incoming 3 defect (head.finish - head.start))
          3 defect (t - head.finish) = gronwallBound incoming 3 defect (t - head.start) := by
      rw [gronwall_join]
      congr 1
      ring
    constructor
    · rw [← combine]
      exact last
    · intro segment member t time
      rcases List.mem_cons.mp member with rfl | member
      · exact localBound t time
      · rw [← combine]
        exact interior segment member t time

open VectorQuadraticTwoStepSource (Claim Valid)

noncomputable def initialState : State := ![1 / 2, 1 / 2]

noncomputable def firstMidpoint (claim : Claim) : State :=
  ![(claim.first.midpoint0 : ℝ), (claim.first.midpoint1 : ℝ)]

noncomputable def firstEndpoint (claim : Claim) : State :=
  ![(claim.first.next0 : ℝ), (claim.first.next1 : ℝ)]

noncomputable def secondMidpoint (claim : Claim) : State :=
  ![(claim.second.midpoint0 : ℝ), (claim.second.midpoint1 : ℝ)]

noncomputable def finalState (claim : Claim) : State :=
  ![(claim.second.next0 : ℝ), (claim.second.next1 : ℝ)]

noncomputable def segments (claim : Claim) : List Segment :=
  [⟨0, 1 / 20, initialState, firstMidpoint claim⟩,
   ⟨1 / 20, 1 / 10, firstMidpoint claim, firstEndpoint claim⟩,
   ⟨1 / 10, 3 / 20, firstEndpoint claim, secondMidpoint claim⟩,
   ⟨3 / 20, 1 / 5, secondMidpoint claim, finalState claim⟩]

private theorem half_stage_valid {start finish : ℝ} {initial terminal : State}
    (half : finish - start = 1 / 20)
    (initial_box : inLotkaVolterraBox initial) (terminal_box : inLotkaVolterraBox terminal)
    (defect0 : ∀ tau, 0 ≤ tau → tau ≤ 1 →
      |vectorQuadraticStageDefect lotkaVolterraField initial terminal (1 / 20) tau 0| ≤ 1)
    (defect1 : ∀ tau, 0 ≤ tau → tau ≤ 1 →
      |vectorQuadraticStageDefect lotkaVolterraField initial terminal (1 / 20) tau 1| ≤ 1) :
    (Segment.mk start finish initial terminal).Valid 1 := by
  refine ⟨by dsimp; linarith, initial_box, terminal_box, fun tau time i => ?_⟩
  change |vectorQuadraticStageDefect lotkaVolterraField initial terminal
    (finish - start) tau i| ≤ 1
  rw [half]
  fin_cases i
  · exact defect0 tau time.1 time.2
  · exact defect1 tau time.1 time.2

/-- Reconstruct the entire affine candidate from the four actual RK2 states.
Its continuous defect is bounded by the producer's declared defect one. -/
theorem checked_segments {claim : Claim} (valid : Valid claim) :
    CheckedPath 1 0 initialState (segments claim) (1 / 5) (finalState claim) := by
  have correct := VectorQuadraticTwoStepSource.valid_correct valid
  obtain ⟨fm0, fm1, fn0, fn1, fd00, fd01, fd10, fd11, _⟩ := valid.1
  obtain ⟨sm0, sm1, sn0, sn1, sd00, sd01, sd10, sd11, _⟩ := valid.2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, first00, first01, first10, first11, _⟩ := correct.1
  obtain ⟨_, _, _, _, second00, second01, second10, second11, _⟩ := correct.2.2.2
  have initial : initialState = (fun _ => 1 / 2) := by
    funext i
    fin_cases i <;> rfl
  have midpoint1 : firstMidpoint claim = ![41 / 80, 39 / 80] := by
    norm_num [firstMidpoint, fm0, fm1]
  have endpoint1 : firstEndpoint claim = ![33681 / 64000, 30479 / 64000] := by
    norm_num [firstEndpoint, fn0, fn1]
  have midpoint2 : secondMidpoint claim = ![44240700801 / 81920000000, 38089027199 / 81920000000] := by
    norm_num [secondMidpoint, sm0, sm1]
  have endpoint2 : finalState claim = ![37256201209505809913601 / 67108864000000000000000,
      30524380051970030086399 / 67108864000000000000000] := by
    norm_num [finalState, sn0, sn1]
  simp only [segments, initial, midpoint1, endpoint1, midpoint2, endpoint2]
  refine .cons (half_stage_valid (by norm_num) ?_ ?_ ?_ ?_)
    (.cons (half_stage_valid (by norm_num) ?_ ?_ ?_ ?_)
      (.cons (half_stage_valid (by norm_num) ?_ ?_ ?_ ?_)
        (.cons (half_stage_valid (by norm_num) ?_ ?_ ?_ ?_) (.done _ _))))
  all_goals try solve | norm_num [inLotkaVolterraBox]
  · exact fun tau lower upper => (first00 tau lower upper).trans (by norm_num [fd00])
  · exact fun tau lower upper => (first10 tau lower upper).trans (by norm_num [fd10])
  · exact fun tau lower upper => (first01 tau lower upper).trans (by norm_num [fd01])
  · exact fun tau lower upper => (first11 tau lower upper).trans (by norm_num [fd11])
  · exact fun tau lower upper => (second00 tau lower upper).trans (by norm_num [sd00])
  · exact fun tau lower upper => (second10 tau lower upper).trans (by norm_num [sd10])
  · exact fun tau lower upper => (second01 tau lower upper).trans (by norm_num [sd01])
  · exact fun tau lower upper => (second11 tau lower upper).trans (by norm_num [sd11])

theorem accumulated_radius {elapsed : ℝ} (elapsed_le : elapsed ≤ 1 / 5) :
    gronwallBound 0 3 1 elapsed ≤ (lotkaVolterraTwoStepTrajectoryError : ℝ) := by
  have growth := lotka_volterra_exp_le_growth
  have growth_nonnegative : 0 ≤ (lotkaVolterraGrowth : ℝ) :=
    (Real.exp_pos _).le.trans growth
  have exp_bound : Real.exp (3 * elapsed) ≤
      (lotkaVolterraGrowth : ℝ) * (lotkaVolterraGrowth : ℝ) := by
    calc
      _ ≤ Real.exp (3 / 10 + 3 / 10) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (3 / 10) * Real.exp (3 / 10) := Real.exp_add _ _
      _ ≤ _ := mul_le_mul growth growth (Real.exp_pos _).le growth_nonnegative
  simp only [gronwallBound_of_K_ne_0 (by norm_num : (3 : ℝ) ≠ 0), zero_mul, zero_add]
  calc
    _ ≤ 1 / 3 * ((lotkaVolterraGrowth : ℝ) * (lotkaVolterraGrowth : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right exp_bound 1) (by norm_num)
    _ = _ := by
      rw [lotka_volterra_two_step_trajectory_error_cast, gronwallStep,
        lotka_volterra_trajectory_error_cast, gronwallStep]
      ring

/-- The encoded accumulated radius bounds the real error everywhere along the
actual candidate path, conditional on the exact in-box solution premises. -/
theorem checked_trajectory_bound {claim : Claim} (valid : Valid claim)
    {solution : ℝ → State} (exactSolution : FollowsModel solution 0 (1 / 5))
    (initial : solution 0 = initialState) :
    dist (finalState claim) (solution (1 / 5)) ≤ (claim.second.trajectoryError : ℝ) ∧
    ∀ segment ∈ segments claim, ∀ t ∈ Icc segment.start segment.finish,
      dist (segment.at t) (solution t) ≤ (claim.second.trajectoryError : ℝ) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, radius⟩ := valid.2
  rw [radius]
  have path := checked_segments valid
  obtain ⟨endpoint, interior⟩ :=
    path.error_bound (incoming := 0) (by norm_num) exactSolution (by simp [initial])
  simp only [sub_zero] at endpoint interior
  exact ⟨endpoint.trans (accumulated_radius le_rfl), fun segment member t time =>
    (interior segment member t time).trans (accumulated_radius (time.2.trans (path.finish_le member)))⟩

open GeoLean.Wire
open VectorQuadraticSource (object? field? literal? rational? rationalLiteral?
  rationals? decodeCompleteModel decodeDomain)

structure Demand where
  endpoint0 : ℚ
  endpoint1 : ℚ
  maximumError : ℚ
  deriving DecidableEq

noncomputable def Demand.endpoint (demand : Demand) : State :=
  ![(demand.endpoint0 : ℝ), (demand.endpoint1 : ℝ)]

def Demand.Matches (demand : Demand) (claim : Claim) : Prop :=
  demand.endpoint0 = claim.second.next0 ∧ demand.endpoint1 = claim.second.next1

instance (demand : Demand) (claim : Claim) : Decidable (demand.Matches claim) := by
  unfold Demand.Matches
  infer_instance

/-- The request selects the entire registered model and interval separately from
the producer, together with its exact expected endpoint and admissible error. -/
def decodeDemand (value : Value) : Option Demand := do
  let fields ← object? ["format", "scheme", "model", "domain", "initial_time", "initial_state",
    "initial_error", "final_time", "endpoint", "maximum_error"] value
  literal? "geolean-vector-quadratic-trajectory-request/1" (← field? fields "format")
  literal? "explicit_midpoint" (← field? fields "scheme")
  decodeCompleteModel (← field? fields "model")
  decodeDomain (← field? fields "domain")
  rationalLiteral? 0 (← field? fields "initial_time")
  rationals? [1 / 2, 1 / 2] (← field? fields "initial_state")
  rationalLiteral? 0 (← field? fields "initial_error")
  rationalLiteral? (1 / 5) (← field? fields "final_time")
  match ← field? fields "endpoint" with
  | .array [first, second] =>
    some ⟨← rational? first, ← rational? second, ← rational? (← field? fields "maximum_error")⟩
  | _ => none

inductive Failure where
  | requestRejected
  | packetRejected
  | stageArithmeticRejected
  | endpointMismatch
  | maximumErrorExceeded
  deriving DecidableEq, Repr

structure OriginalReplay (request packet : List UInt8) (limits : Limits) where
  demand : Demand
  requested : Fields.decodeBytes decodeDemand request limits = some demand
  claim : Claim
  solver : VectorQuadraticTwoStepSource.OriginalCertificate packet limits claim
  endpoint_matches : demand.Matches claim
  within_limit : claim.second.trajectoryError ≤ demand.maximumError

/-- Failure reports preserve the distinction between original wire admission,
solver stage accuracy, the selected exact output and the requested radius. -/
def replay (request packet : List UInt8) (limits : Limits) :
    Except Failure (OriginalReplay request packet limits) :=
  match requested : Fields.decodeBytes decodeDemand request limits with
  | none => .error .requestRejected
  | some demand =>
    match decoded : Fields.decodeBytes VectorQuadraticTwoStepSource.decodePacket packet limits with
    | none => .error .packetRejected
    | some claim =>
      if checked : Valid claim then
        if endpoint : demand.Matches claim then
          if radius : claim.second.trajectoryError ≤ demand.maximumError then
            .ok ⟨demand, requested, claim, ⟨claim, decoded, rfl, checked⟩, endpoint, radius⟩
          else .error .maximumErrorExceeded
        else .error .endpointMismatch
      else .error .stageArithmeticRejected

theorem OriginalReplay.originals {request packet limits} (result : OriginalReplay request packet limits) :
    (∃ value, Grammar.ByteDocument request value ∧ Grammar.Admissible limits request value ∧
      decodeDemand value = some result.demand) ∧
      VectorQuadraticTwoStepSource.Meaning packet limits result.claim ∧ result.claim.correct :=
  ⟨Fields.decodeBytes_sound result.requested, result.solver.sound⟩

theorem OriginalReplay.continuous {request packet limits} (result : OriginalReplay request packet limits)
    {solution : ℝ → State} (exactSolution : FollowsModel solution 0 (1 / 5))
    (initial : solution 0 = initialState) :
    dist result.demand.endpoint (solution (1 / 5)) ≤ (result.demand.maximumError : ℝ) ∧
    ∀ segment ∈ segments result.claim, ∀ t ∈ Icc segment.start segment.finish,
      dist (segment.at t) (solution t) ≤ (result.demand.maximumError : ℝ) := by
  have valid : Valid result.claim := by
    simpa only [result.solver.exact_claim] using result.solver.valid
  have exactEndpoint : result.demand.endpoint = finalState result.claim := by
    unfold Demand.endpoint finalState
    rw [result.endpoint_matches.1, result.endpoint_matches.2]
  have limit : (result.claim.second.trajectoryError : ℝ) ≤ (result.demand.maximumError : ℝ) := by
    exact_mod_cast result.within_limit
  obtain ⟨endpoint, interior⟩ := checked_trajectory_bound valid exactSolution initial
  rw [exactEndpoint]
  exact ⟨endpoint.trans limit, fun segment member t time => (interior segment member t time).trans limit⟩

#print axioms box_lipschitz
#print axioms Segment.at_finish
#print axioms Segment.in_box
#print axioms Segment.error_bound
#print axioms CheckedPath.ordered
#print axioms CheckedPath.error_bound
#print axioms checked_segments
#print axioms accumulated_radius
#print axioms checked_trajectory_bound
#print axioms OriginalReplay.originals
#print axioms OriginalReplay.continuous

end GeoLean.Dynamics.VectorQuadraticTrajectory

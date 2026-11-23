import GeoLean.Dynamics.FEMReservoirSampling
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! A verifier-owned Taylor trajectory for an affine reservoir model. The
first omitted derivative term gives an exact residual bound. Initial error
and uncertainty in the registered constant drive are charged separately. -/
namespace GeoLean.Dynamics.AffineTerminalEnclosure

open Set ContinuousLinearMap
open ForcedMultirateHistory FEMForcingTransfer
open GeoLean.Nonlinear (rationalExpUpper)

def linear (m : Model) (p : Point) : Point :=
  ⟨m.slow.selfRate * p.slow + m.slow.otherRate * p.fast,
    m.fast.selfRate * p.fast + m.fast.otherRate * p.slow⟩

def coefficient (m : Model) (initial : Point) : ℕ → Point
  | 0 => ⟨m.slow.eval initial.slow initial.fast, m.fast.eval initial.fast initial.slow⟩
  | n + 1 =>
    let next := linear m (coefficient m initial n)
    ⟨next.slow / ((n : ℚ) + 2), next.fast / ((n : ℚ) + 2)⟩

def center (m : Model) (initial : Point) (order : ℕ) (duration : ℚ) : Point :=
  ⟨initial.slow + ∑ n ∈ Finset.range (order + 1), duration ^ (n + 1) * (coefficient m initial n).slow,
    initial.fast + ∑ n ∈ Finset.range (order + 1), duration ^ (n + 1) * (coefficient m initial n).fast⟩

def magnitude (v : Point) : ℚ := max |v.slow| |v.fast|

def residual (m : Model) (initial : Point) (order : ℕ) (duration : ℚ) : ℚ :=
  duration ^ (order + 1) * magnitude (linear m (coefficient m initial order))

def forcingRadius (reg : Registration) (m : Model) (lower upper : ℚ) : ℚ :=
  let offset := m.nominalOffset reg.slowForcing
  max |reg.transfer lower - offset| |reg.transfer upper - offset|

def radius (m : Model) (initial : Point) (order growthDegree : ℕ) (duration incoming forcing : ℚ) : ℚ :=
  let growth := rationalExpUpper growthDegree (m.lipschitz * duration)
  incoming * growth + (residual m initial order duration + forcing) * integratedGrowth m.lipschitz duration growth

private noncomputable def linearReal (m : Model) : RealPoint →L[ℝ] RealPoint :=
  let slow := ContinuousLinearMap.fst ℝ ℝ ℝ
  let fast := ContinuousLinearMap.snd ℝ ℝ ℝ
  ((m.slow.selfRate : ℝ) • slow + (m.slow.otherRate : ℝ) • fast).prod
    ((m.fast.selfRate : ℝ) • fast + (m.fast.otherRate : ℝ) • slow)

private theorem linear_cast (m : Model) (p : Point) : linearReal m p.real = (linear m p).real := by
  apply Prod.ext <;> simp [linearReal, linear, Point.real, smul_eq_mul]

private theorem field_eq (m : Model) (v : RealPoint) :
    m.field v = linearReal m v + ((m.slow.offset : ℝ), (m.fast.offset : ℝ)) := by
  apply Prod.ext <;> simp [linearReal, Model.field, Rate.evalReal, smul_eq_mul]

private theorem coefficient_first (m : Model) (initial : Point) :
    (coefficient m initial 0).real = m.field initial.real := by
  apply Prod.ext <;> simp [coefficient, Model.field, Rate.eval, Rate.evalReal, Point.real]

private theorem coefficient_step (m : Model) (initial : Point) (n : ℕ) :
    ((n : ℝ) + 2) • (coefficient m initial (n + 1)).real = linearReal m (coefficient m initial n).real := by
  have positive : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  rw [linear_cast]
  apply Prod.ext <;> simp [coefficient, Point.real, smul_eq_mul, mul_div_cancel₀, positive.ne']

private noncomputable def polynomial (m : Model) (initial : Point) (order : ℕ) (elapsed : ℝ) : RealPoint :=
  initial.real + ∑ n ∈ Finset.range (order + 1), elapsed ^ (n + 1) • (coefficient m initial n).real

private noncomputable def derivative (m : Model) (initial : Point) (order : ℕ) (elapsed : ℝ) : RealPoint :=
  (coefficient m initial 0).real +
    ∑ n ∈ Finset.range order, elapsed ^ (n + 1) • linearReal m (coefficient m initial n).real

private theorem polynomial_hasDerivAt (m : Model) (initial : Point) (order : ℕ) (t : ℝ) :
    HasDerivAt (polynomial m initial order) (derivative m initial order t) t := by
  have term (n : ℕ) : HasDerivAt (fun x : ℝ => x ^ (n + 1) • (coefficient m initial n).real)
      ((((n : ℝ) + 1) * t ^ n) • (coefficient m initial n).real) t := by
    simpa using ((hasDerivAt_id' t).pow (n + 1)).smul_const (coefficient m initial n).real
  have sum := (HasDerivAt.fun_sum (u := Finset.range (order + 1)) (fun n _ => term n)).const_add initial.real
  convert sum using 1
  unfold derivative
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_succ, Nat.cast_zero, zero_add, pow_zero, mul_one, one_smul]
  conv_rhs => rw [add_comm]
  apply congrArg ((coefficient m initial 0).real + ·)
  apply Finset.sum_congr rfl
  intro n _
  rw [← coefficient_step m initial n, ← mul_smul]
  congr 1
  ring

private theorem polynomial_at_start (m : Model) (initial : Point) (order : ℕ) :
    polynomial m initial order 0 = initial.real := by
  simp [polynomial]

private theorem center_cast (m : Model) (initial : Point) (order : ℕ) (duration : ℚ) :
    polynomial m initial order (duration : ℝ) = (center m initial order duration).real := by
  apply Prod.ext <;>
    simp [polynomial, center, Point.real, Prod.fst_sum, Prod.snd_sum, smul_eq_mul, Rat.cast_sum]

private theorem residual_eq (m : Model) (initial : Point) (order : ℕ) (t : ℝ) :
    m.field (polynomial m initial order t) = derivative m initial order t +
      t ^ (order + 1) • linearReal m (coefficient m initial order).real := by
  unfold polynomial derivative
  have origin := coefficient_first m initial
  rw [field_eq] at origin
  rw [field_eq, map_add, map_sum, Finset.sum_range_succ, origin]
  simp only [map_smul]
  abel

private theorem defect_le (m : Model) (initial : Point) (order : ℕ) (duration : ℚ)
    {t : ℝ} (within : t ∈ Icc 0 (duration : ℝ)) :
    dist (derivative m initial order t) (m.field (polynomial m initial order t)) ≤
      (residual m initial order duration : ℝ) := by
  rw [residual_eq, dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, linear_cast]
  have power : 0 ≤ t ^ (order + 1) := pow_nonneg within.1 _
  rw [Real.norm_eq_abs, abs_of_nonneg power]
  simp only [residual, magnitude, Point.real, Prod.norm_def, Real.norm_eq_abs, Rat.cast_mul,
    Rat.cast_pow, Rat.cast_max, Rat.cast_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ within.1 within.2 _) (by positivity)

private theorem forcing_le {reg : Registration} {m : Model} {lower upper : ℚ} {q : ℝ}
    (fem : q ∈ Icc (lower : ℝ) (upper : ℝ)) (v : RealPoint) :
    dist (m.forcedField reg.slowForcing (reg.transferReal q) v) (m.field v) ≤ (forcingRadius reg m lower upper : ℝ) := by
  let nominal := m.nominalOffset reg.slowForcing
  let r := forcingRadius reg m lower upper
  let f : Forcing := ⟨0, nominal - r, nominal + r⟩
  have covers : CoversEndpoints reg lower upper f := by
    have left := abs_le.mp (le_max_left |reg.transfer lower - nominal| |reg.transfer upper - nominal|)
    have right := abs_le.mp (le_max_right |reg.transfer lower - nominal| |reg.transfer upper - nominal|)
    dsimp [CoversEndpoints, f, r, forcingRadius, nominal] at *
    exact ⟨by linarith [left.1], by linarith [left.2], by linarith [right.1], by linarith [right.2]⟩
  have symmetric : f.lower + f.upper = 2 * nominal := by dsimp [f]; ring
  have exactRadius : f.radius = r := by dsimp [Forcing.radius, f]; ring
  simpa only [exactRadius] using Forcing.dist_to_nominal f m reg.slowForcing symmetric v (affine_image_mem fem covers)

/-- Use the polynomial residual on the full original horizon, allowing a
nonzero initial radius and any FEM output in the checked interval. -/
theorem endpoint_enclosed {m : Model} {reg : Registration} {lower upper : ℚ} {q : ℝ}
    {initial : Point} {start finish incoming : ℚ} (order growthDegree : ℕ)
    (span : start ≤ finish)
    (tail : m.lipschitz * (finish - start) / ((growthDegree : ℚ) + 2) < 1)
    (fem : q ∈ Icc (lower : ℝ) (upper : ℝ)) {solution : ℝ → RealPoint}
    (continuous : ContinuousOn solution (Icc (start : ℝ) (finish : ℝ)))
    (equation : ∀ t ∈ Ico (start : ℝ) (finish : ℝ), HasDerivWithinAt solution
      (m.forcedField reg.slowForcing (reg.transferReal q) (solution t)) (Ici t) t)
    (initialError : dist initial.real (solution (start : ℝ)) ≤ (incoming : ℝ)) :
    dist (center m initial order (finish - start)).real (solution (finish : ℝ)) ≤
      (radius m initial order growthDegree (finish - start) incoming (forcingRadius reg m lower upper) : ℝ) := by
  let duration := finish - start
  let candidate := fun t : ℝ => polynomial m initial order (t - (start : ℝ))
  let slope := fun t : ℝ => derivative m initial order (t - (start : ℝ))
  have deriv (t : ℝ) : HasDerivAt candidate (slope t) t := by
    simpa [candidate, slope, Function.comp_def] using
      (polynomial_hasDerivAt m initial order (t - (start : ℝ))).scomp t ((hasDerivAt_id' t).sub_const (start : ℝ))
  have signed : 0 ≤ duration := sub_nonneg.mpr span
  have exactSpan : (finish : ℝ) - (start : ℝ) = (duration : ℝ) := by simp [duration]
  have atStart : candidate (start : ℝ) = initial.real := by simp [candidate, polynomial_at_start]
  have residualPositive : 0 ≤ residual m initial order duration :=
    mul_nonneg (pow_nonneg signed _) ((abs_nonneg _).trans (le_max_left _ _))
  have forcingPositive : 0 ≤ forcingRadius reg m lower upper := (abs_nonneg _).trans (le_max_left _ _)
  have enclosure := trajectory_stage_bound (E := RealPoint) growthDegree m.lipschitz duration
    m.lipschitz_nonnegative signed exactSpan tail (field := fun _ => m.field)
    (fun _ => m.field_lipschitz) (fun t _ => (deriv t).continuousAt.continuousWithinAt) continuous
    (fun t _ => (deriv t).hasDerivWithinAt) equation
    (fun t ht => defect_le m initial order duration
      ⟨sub_nonneg.mpr ht.1, exactSpan ▸ sub_le_sub_right ht.2.le (start : ℝ)⟩)
    (fun t _ => forcing_le fem (solution t)) (atStart.symm ▸ initialError)
    (by exact_mod_cast add_nonneg residualPositive forcingPositive)
    (t := (finish : ℝ)) ⟨by exact_mod_cast span, le_rfl⟩
  have atFinish : candidate (finish : ℝ) = (center m initial order duration).real := by
    simp only [candidate, exactSpan, center_cast]
  simpa only [atFinish, radius, Rat.cast_add, Rat.cast_mul] using enclosure

private theorem chain_equation {m : Model} {degree : Nat} {slow : Bool} {initial : State}
    {stages : List (Stage × Forcing)} {steps : List TraceStep} {last : TraceStep}
    {solution : ℝ → RealPoint} {forcing : ℝ}
    (run : checkChain m degree slow initial stages = some steps) (terminal : steps.getLast? = some last)
    (laws : ∀ entry ∈ stages, FollowsConstant m slow entry.1 solution forcing) :
    initial.time ≤ last.next.time ∧
    ∀ t ∈ Ico (initial.time : ℝ) (last.next.time : ℝ),
      HasDerivWithinAt solution (m.forcedField slow forcing (solution t)) (Ici t) t := by
  induction stages generalizing initial steps with
  | nil =>
    have empty : ([] : List TraceStep) = steps := Option.some.inj run
    subst steps
    simp at terminal
  | cons entry tail ih =>
    obtain ⟨stage, band⟩ := entry
    simp only [checkChain] at run
    obtain ⟨next, first, remaining⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨rest, checkedRest, collected⟩ := Option.bind_eq_some_iff.mp remaining
    let head : TraceStep := ⟨initial, stage, band, next⟩
    have shape : head :: rest = steps := Option.some.inj collected
    subst steps
    obtain ⟨_, _, valid, advanced⟩ := checkStage_conditions first
    have start : initial.time = stage.start := valid.1.1
    have finish : stage.finish = next.time := congrArg State.time advanced
    have ordered : initial.time ≤ next.time := by
      rw [start, ← finish]
      exact (sub_pos.mp valid.1.2.1).le
    have firstLaw := (laws (stage, band) (by simp)).2
    rw [← start, finish] at firstLaw
    cases rest with
    | nil =>
      have same : head = last := Option.some.inj terminal
      simpa only [← same, head] using And.intro ordered firstLaw
    | cons entry more =>
      have tailLast : (entry :: more).getLast? = some last := by simpa using terminal
      obtain ⟨tailOrder, tailLaw⟩ := ih checkedRest tailLast (fun e member => laws e (List.mem_cons_of_mem _ member))
      refine ⟨ordered.trans tailOrder, ?_⟩
      intro t inside
      by_cases before : t < (next.time : ℝ)
      · exact firstLaw t ⟨inside.1, before⟩
      · exact tailLaw t ⟨le_of_not_gt before, inside.2⟩

/-- Specialize the analytic bound to the full decoded stage schedule. At a
shared knot use the right derivative from the following stage. -/
theorem history_endpoint {h : History} {result : Result} {reg : Registration}
    {packet : GeoLean.FEM.AnisotropicSource.Packet} {lower upper : ℚ} {q : ℝ} (order : ℕ)
    (checked : h.checkEnclosure = some result)
    (tail : h.model.lipschitz * (result.final.time - h.initial.time) / ((h.degree : ℚ) + 2) < 1)
    (fem : q ∈ Icc (lower : ℝ) (upper : ℝ)) (registered : TransferConditions reg packet h lower upper)
    {solution : ℝ → RealPoint}
    (initial : dist h.initial.value.real (solution (h.initial.time : ℝ)) ≤ (h.initial.numerical : ℝ))
    (laws : ∀ entry ∈ h.stages, FollowsConstant h.model reg.slowForcing entry.1 solution (reg.transferReal q)) :
    let duration := result.final.time - h.initial.time
    dist (center h.model h.initial.value order duration).real (solution (result.final.time : ℝ)) ≤
      (radius h.model h.initial.value order h.degree duration h.initial.numerical (forcingRadius reg h.model lower upper) : ℝ) := by
  obtain ⟨_, steps, last, observations, chain, terminal, _, rfl⟩ := History.enclosure_view checked
  obtain ⟨span, equation⟩ := chain_equation (slow := reg.slowForcing)
    (by simpa only [History.chain, registered.2.1] using chain) terminal laws
  have continuous := checkChain_continuous chain terminal (constant_stage_laws fem registered laws)
  exact endpoint_enclosed order h.degree span tail fem continuous equation initial

#print axioms endpoint_enclosed
#print axioms history_endpoint

end GeoLean.Dynamics.AffineTerminalEnclosure

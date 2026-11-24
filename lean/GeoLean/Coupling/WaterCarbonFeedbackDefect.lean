import GeoLean.Coupling.WaterCarbonFeedbackRuns
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.IntervalCases

/-! Reconstruct the polynomial residual of each registered affine trajectory
segment and bound it with the exact rational Bernstein controls. -/
namespace GeoLean.Coupling.WaterCarbonFeedbackDefect

open GeoLean.Coupling.WaterCarbonFeedbackDynamics (Model Term)
open GeoLean.Coupling.WaterCarbonFeedbackRuns (Point RealPoint Segment Registered Role)
open scoped BigOperators
open Set

abbrev Coefficients := List ℚ

private def add : Coefficients → Coefficients → Coefficients
  | [], ys => ys
  | xs, [] => xs
  | a :: xs, b :: ys => (a + b) :: add xs ys

private def scale (factor : ℚ) (cs : Coefficients) : Coefficients := cs.map (factor * ·)

private def mulAffine (left right : ℚ) (cs : Coefficients) : Coefficients :=
  add (scale left cs) (0 :: scale (right - left) cs)

private def mulPower (left right : ℚ) : Nat → Coefficients → Coefficients
  | 0, cs => cs
  | n + 1, cs => mulAffine left right (mulPower left right n cs)

private def trim : Coefficients → Coefficients
  | [] => []
  | a :: rest =>
    let tail := trim rest
    if a = 0 ∧ tail = [] then [] else a :: tail

def slope (segment : Segment) : Point :=
  let duration := segment.interval.2 - segment.interval.1
  ((segment.right.1 - segment.left.1) / duration, (segment.right.2 - segment.left.2) / duration)

private def substitute (segment : Segment) (term : Term) : Coefficients :=
  mulPower segment.left.1 segment.right.1 term.waterPower
    (mulPower segment.left.2 segment.right.2 term.carbonPower [term.coefficient])

def residual (segment : Segment) (rate : ℚ) (equation : List Term) : Coefficients :=
  trim (add [rate] (scale (-1) (equation.foldr (fun term cs => add (substitute segment term) cs) [])))

private def powerControl {K : Type*} [Field K] (degree index power : Nat) : K :=
  (index.choose power : K) / (degree.choose power : K)

private def control (cs : Coefficients) (index : Fin (cs.length - 1 + 1)) : ℚ :=
  ∑ term : Fin cs.length, cs[term] * powerControl (cs.length - 1) index term

def radius (cs : Coefficients) : ℚ :=
  (List.ofFn (fun index => |control cs index|)).foldl max 0

private theorem foldMax_le_of_mem {values : List ℚ} {initial item : ℚ} (member : item ∈ values) :
    item ≤ values.foldl max initial := by
  have initial_le (rest : List ℚ) (start : ℚ) : start ≤ rest.foldl max start := by
    induction rest generalizing start with
    | nil => exact le_rfl
    | cons first rest ih => exact (le_max_left start first).trans (ih (max start first))
  induction values generalizing initial with
  | nil => simp at member
  | cons first rest ih =>
    rcases List.mem_cons.mp member with rfl | next
    · exact (le_max_right _ _).trans (initial_le rest _)
    · exact ih next

noncomputable section

private def affine (left right : ℚ) (phase : ℝ) : ℝ :=
  (left : ℝ) + ((right : ℝ) - left) * phase

def normalized (segment : Segment) (phase : ℝ) : RealPoint :=
  (affine segment.left.1 segment.right.1 phase, affine segment.left.2 segment.right.2 phase)

def candidate (segment : Segment) (time : ℝ) : RealPoint :=
  let elapsed := time - (segment.interval.1 : ℝ)
  ((segment.left.1 : ℝ) + elapsed * ((slope segment).1 : ℝ),
    (segment.left.2 : ℝ) + elapsed * ((slope segment).2 : ℝ))

theorem candidate_deriv (segment : Segment) (time : ℝ) :
    HasDerivAt (candidate segment) (GeoLean.Coupling.WaterCarbonFeedbackRuns.Point.real (slope segment)) time := by
  have elapsed := (hasDerivAt_id time).sub_const (segment.interval.1 : ℝ)
  have water := ((elapsed.mul_const ((slope segment).1 : ℝ)).const_add (segment.left.1 : ℝ))
  have carbon := ((elapsed.mul_const ((slope segment).2 : ℝ)).const_add (segment.left.2 : ℝ))
  simpa [candidate, GeoLean.Coupling.WaterCarbonFeedbackRuns.Point.real, id] using water.prodMk carbon

private theorem candidate_normalized (segment : Segment) (time : ℝ) :
    candidate segment time = normalized segment
      ((time - (segment.interval.1 : ℝ)) / ((segment.interval.2 : ℝ) - segment.interval.1)) := by
  apply Prod.ext <;> simp only [candidate, normalized, affine, slope, Rat.cast_div, Rat.cast_sub] <;> ring

private def eval (phase : ℝ) : Coefficients → ℝ
  | [] => 0
  | a :: rest => (a : ℝ) + phase * eval phase rest

private theorem eval_add (phase : ℝ) (xs ys : Coefficients) :
    eval phase (add xs ys) = eval phase xs + eval phase ys := by
  induction xs generalizing ys with
  | nil => simp [add, eval]
  | cons a rest ih =>
    cases ys with
    | nil => simp [add, eval]
    | cons b tail =>
      simp only [add, eval, Rat.cast_add, ih]
      ring

private theorem eval_scale (phase : ℝ) (factor : ℚ) (cs : Coefficients) :
    eval phase (scale factor cs) = (factor : ℝ) * eval phase cs := by
  induction cs with
  | nil => simp [scale, eval]
  | cons a rest ih =>
    change (↑(factor * a) : ℝ) + phase * eval phase (scale factor rest) = _
    rw [Rat.cast_mul, ih]
    change _ = (factor : ℝ) * ((a : ℝ) + phase * eval phase rest)
    ring

private theorem eval_mulAffine (phase : ℝ) (left right : ℚ) (cs : Coefficients) :
    eval phase (mulAffine left right cs) = affine left right phase * eval phase cs := by
  rw [mulAffine, eval_add, eval_scale]
  change (left : ℝ) * eval phase cs + (↑(0 : ℚ) + phase * eval phase (scale (right - left) cs)) = _
  rw [eval_scale, Rat.cast_zero, Rat.cast_sub, affine]
  ring

private theorem eval_mulPower (phase : ℝ) (left right : ℚ) (power : Nat) (cs : Coefficients) :
    eval phase (mulPower left right power cs) = affine left right phase ^ power * eval phase cs := by
  induction power with
  | zero => simp [mulPower]
  | succ n ih => rw [mulPower, eval_mulAffine, ih, pow_succ]; ring

private theorem eval_trim (phase : ℝ) (cs : Coefficients) : eval phase (trim cs) = eval phase cs := by
  induction cs with
  | nil => rfl
  | cons a rest ih =>
    by_cases zero : a = 0 ∧ trim rest = []
    · obtain ⟨zero, empty⟩ := zero
      have vanishes : eval phase rest = 0 := by simpa [empty, eval] using ih.symm
      simp [trim, zero, empty, eval, vanishes]
    · simp [trim, zero, eval, ih]

private theorem eval_substitute (segment : Segment) (phase : ℝ) (term : Term) :
    eval phase (substitute segment term) = term.evalReal (normalized segment phase) := by
  simp only [substitute, eval_mulPower, eval, mul_zero, add_zero, Term.evalReal, normalized]
  ring

private theorem eval_residual (segment : Segment) (phase : ℝ) (rate : ℚ) (equation : List Term) :
    eval phase (residual segment rate equation) =
      (rate : ℝ) - (equation.map (·.evalReal (normalized segment phase))).sum := by
  have terms : eval phase (equation.foldr (fun term cs => add (substitute segment term) cs) []) =
      (equation.map (·.evalReal (normalized segment phase))).sum := by
    induction equation with
    | nil => rfl
    | cons term rest ih =>
      simp only [List.foldr_cons, eval_add, eval_substitute, ih, List.map_cons, List.sum_cons]
  rw [residual, eval_trim, eval_add, eval_scale, terms]
  simp [eval, sub_eq_add_neg]

private theorem eval_sum (phase : ℝ) (cs : Coefficients) :
    eval phase cs = ∑ k : Fin cs.length, (cs[k] : ℝ) * phase ^ k.val := by
  induction cs with
  | nil => simp [eval]
  | cons a rest ih =>
    rw [eval, ih]
    change _ = ∑ k : Fin (rest.length + 1), ((a :: rest)[k] : ℝ) * phase ^ k.val
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, pow_zero, mul_one, pow_succ, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    have entry : (a :: rest)[k.succ] = rest[k] := rfl
    rw [entry]
    ring

private def basis (degree index : Nat) (phase : ℝ) : ℝ :=
  (degree.choose index : ℝ) * phase ^ index * (1 - phase) ^ (degree - index)

private theorem basis_nonnegative (degree index : Nat) {phase : ℝ} (inside : 0 ≤ phase ∧ phase ≤ 1) :
    0 ≤ basis degree index phase :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg inside.1 _)) (pow_nonneg (sub_nonneg.mpr inside.2) _)

private theorem basis_sum (degree : Nat) (phase : ℝ) :
    (∑ i : Fin (degree + 1), basis degree i phase) = 1 := by
  rw [← Finset.sum_range (fun i => basis degree i phase)]
  calc
    _ = ∑ i ∈ Finset.range (degree + 1), phase ^ i * (1 - phase) ^ (degree - i) * (degree.choose i : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold basis
      ring
    _ = (phase + (1 - phase)) ^ degree := (add_pow phase (1 - phase) degree).symm
    _ = 1 := by rw [show phase + (1 - phase) = 1 by ring, one_pow]

set_option maxHeartbeats 1800000 in
private theorem power_expands (degree power : Nat) (within : power ≤ degree)
    (supported : degree ≤ 5) (phase : ℝ) :
    (∑ i : Fin (degree + 1), basis degree i phase * powerControl degree i power) = phase ^ power := by
  rw [← Finset.sum_range (fun i => basis degree i phase * powerControl degree i power)]
  interval_cases degree <;> interval_cases power <;>
    norm_num [Finset.sum_range_succ, basis, powerControl, Nat.choose] <;> ring

private theorem eval_le_radius (cs : Coefficients) (supported : cs.length ≤ 6)
    {phase : ℝ} (inside : 0 ≤ phase ∧ phase ≤ 1) : |eval phase cs| ≤ (radius cs : ℝ) := by
  let degree := cs.length - 1
  have castControl (index : Fin (degree + 1)) : (control cs index : ℝ) =
      ∑ term : Fin cs.length, (cs[term] : ℝ) * powerControl degree index term := by
    simp [control, degree, powerControl, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast]
  have expands : (∑ index : Fin (degree + 1), basis degree index phase * (control cs index : ℝ)) =
      eval phase cs := by
    rw [eval_sum]
    simp only [castControl, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro term _
    simp only [mul_left_comm (basis degree _ phase) (cs[term] : ℝ)]
    have valid := term.isLt
    have powers : term.val ≤ degree := by dsimp [degree]; omega
    have cap : degree ≤ 5 := by dsimp [degree]; omega
    rw [← Finset.mul_sum, power_expands degree term.val powers cap]
  have bounded (index : Fin (degree + 1)) : |(control cs index : ℝ)| ≤ (radius cs : ℝ) := by
    exact_mod_cast (foldMax_le_of_mem (List.mem_ofFn.mpr ⟨index, rfl⟩) : |control cs index| ≤ radius cs)
  have lower := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (degree + 1)))) fun index _ =>
    mul_le_mul_of_nonneg_left (abs_le.mp (bounded index)).1 (basis_nonnegative degree index inside)
  have upper := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (degree + 1)))) fun index _ =>
    mul_le_mul_of_nonneg_left (abs_le.mp (bounded index)).2 (basis_nonnegative degree index inside)
  rw [← expands, abs_le]
  exact ⟨by simpa only [← Finset.sum_mul, basis_sum, one_mul] using lower,
    by simpa only [← Finset.sum_mul, basis_sum, one_mul] using upper⟩

end

structure Defects (model : Model) (segment : Segment) : Type where
  ordered : segment.interval.1 < segment.interval.2
  waterDegree : (residual segment (slope segment).1 model.waterTerms).length ≤ 6
  carbonDegree : (residual segment (slope segment).2 model.carbonTerms).length ≤ 6

def Defects.radii {model segment} (_ : Defects model segment) : Point :=
  (radius (residual segment (slope segment).1 model.waterTerms),
    radius (residual segment (slope segment).2 model.carbonTerms))

def check (model : Model) (segment : Segment) : Option (Defects model segment) :=
  if h : segment.interval.1 < segment.interval.2 ∧
      (residual segment (slope segment).1 model.waterTerms).length ≤ 6 ∧
      (residual segment (slope segment).2 model.carbonTerms).length ≤ 6 then
    some ⟨h.1, h.2.1, h.2.2⟩
  else none

theorem Defects.sound {model segment} (checked : Defects model segment) {time : ℝ}
    (inside : time ∈ Icc (segment.interval.1 : ℝ) (segment.interval.2 : ℝ)) :
    let field := model.rhsReal (candidate segment time)
    |((slope segment).1 : ℝ) - field.1| ≤ (checked.radii.1 : ℝ) ∧
    |((slope segment).2 : ℝ) - field.2| ≤ (checked.radii.2 : ℝ) := by
  let phase := (time - (segment.interval.1 : ℝ)) / ((segment.interval.2 : ℝ) - segment.interval.1)
  have duration : 0 < (segment.interval.2 : ℝ) - segment.interval.1 :=
    sub_pos.mpr (by exact_mod_cast checked.ordered)
  have unit : 0 ≤ phase ∧ phase ≤ 1 :=
    ⟨div_nonneg (sub_nonneg.mpr inside.1) duration.le, (div_le_one₀ duration).mpr (sub_le_sub_right inside.2 _)⟩
  dsimp only [Model.rhsReal, Defects.radii]
  rw [candidate_normalized, ← eval_residual, ← eval_residual]
  exact ⟨eval_le_radius _ checked.waterDegree unit, eval_le_radius _ checked.carbonDegree unit⟩

def report {water carbon original} (registered : Registered water carbon original) (role : Role) :
    Option (List (Segment × Point)) :=
  (registered.paths role).mapM fun segment => do
    let proof ← check registered.model segment
    return (segment, proof.radii)

theorem report_sound {water carbon original} (registered : Registered water carbon original) (role : Role)
    {rows : List (Segment × Point)} (accepted : report registered role = some rows) :
    List.Forall₂ (fun segment row => segment = row.1 ∧
      ∃ checked : Defects registered.model segment, checked.radii = row.2) (registered.paths role) rows := by
  unfold report at accepted
  generalize registered.paths role = path at accepted ⊢
  induction path generalizing rows with
  | nil =>
    have empty : [] = rows := Option.some.inj accepted
    rw [← empty]
    exact .nil
  | cons first rest ih =>
    rw [List.mapM_cons] at accepted
    obtain ⟨row, computed, remaining⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨tail, replay, issued⟩ := Option.bind_eq_some_iff.mp remaining
    obtain ⟨proof, _, retained⟩ := Option.bind_eq_some_iff.mp computed
    rw [← Option.some.inj issued, ← Option.some.inj retained]
    exact .cons ⟨rfl, proof, rfl⟩ (ih replay)

def weightedRadius (model : Model) (radii : Point) : ℚ :=
  max (radii.1 / model.water.scale) (radii.2 / model.carbon.scale)

theorem Defects.weighted_sound {model segment} (checked : Defects model segment)
    (waterScale : 0 < model.water.scale) (carbonScale : 0 < model.carbon.scale) {time : ℝ}
    (inside : time ∈ Icc (segment.interval.1 : ℝ) (segment.interval.2 : ℝ)) :
    let field := model.rhsReal (candidate segment time)
    let bound := weightedRadius model checked.radii
    |((slope segment).1 : ℝ) - field.1| ≤ (bound * model.water.scale : ℚ) ∧
    |((slope segment).2 : ℝ) - field.2| ≤ (bound * model.carbon.scale : ℚ) := by
  obtain ⟨water, carbon⟩ := checked.sound inside
  have waterBound := (div_le_iff₀ waterScale).mp
    (le_max_left (checked.radii.1 / model.water.scale) (checked.radii.2 / model.carbon.scale))
  have carbonBound := (div_le_iff₀ carbonScale).mp
    (le_max_right (checked.radii.1 / model.water.scale) (checked.radii.2 / model.carbon.scale))
  exact ⟨water.trans (by exact_mod_cast waterBound), carbon.trans (by exact_mod_cast carbonBound)⟩

end GeoLean.Coupling.WaterCarbonFeedbackDefect

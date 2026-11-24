import GeoLean.Coupling.WaterCarbonFeedbackDefect
import GeoLean.Coupling.WaterCarbonFeedbackStability
import GeoLean.UQ.CoupledDissipation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Continuous comparison in the positive, zero, and negative rate cases
for the registered Water–Carbon equations and the original physical scales. -/
namespace GeoLean.Coupling.WaterCarbonFeedbackComparison

open GeoLean.Coupling.WaterCarbonFeedbackDynamics (Model Term)
open GeoLean.Coupling.WaterCarbonFeedbackRuns (RealPoint Segment)
open GeoLean.Coupling.WaterCarbonFeedbackStock (State)
open GeoLean.Coupling.WaterCarbonFeedbackStability (Checked chord_inDomain fieldAlong_hasDerivAt line partialValue upper)
open Set MeasureTheory

local instance : Fintype State where
  elems := {.water, .carbon}
  complete axis := by cases axis <;> simp

noncomputable section

def component (axis : State) (point : RealPoint) : ℝ :=
  match axis with
  | .water => point.1
  | .carbon => point.2

private def peer : State → State
  | .water => .carbon
  | .carbon => .water

def scale (model : Model) (axis : State) : ℝ :=
  match axis with
  | .water => model.water.scale
  | .carbon => model.carbon.scale

private def equation (model : Model) (axis : State) : List Term :=
  match axis with
  | .water => model.waterTerms
  | .carbon => model.carbonTerms

private def field (terms : List Term) (point : RealPoint) : ℝ :=
  (terms.map (·.evalReal point)).sum

private theorem field_component (model : Model) (axis : State) (point : RealPoint) :
    field (equation model axis) point = component axis (model.rhsReal point) := by
  cases axis <;> rfl

private theorem scale_pos {model : Model} (stability : Checked model) (axis : State) : 0 < scale model axis := by
  cases axis with
  | water =>
    change (0 : ℝ) < (model.water.scale : ℝ)
    exact_mod_cast stability.waterScale
  | carbon =>
    change (0 : ℝ) < (model.carbon.scale : ℝ)
    exact_mod_cast stability.carbonScale

private theorem component_sub (i : State) (right left : RealPoint) :
    component i (right - left) = component i right - component i left := by
  cases i <;> rfl

private theorem field_line_deriv (terms : List Term) (axis : State) (left direction : RealPoint) (t : ℝ) :
    let point := line left direction t
    HasDerivAt (fun u => field terms (line left direction u))
      (partialValue terms axis point * component axis direction +
        partialValue terms (peer axis) point * component (peer axis) direction) t := by
  cases axis with
  | water => exact fieldAlong_hasDerivAt terms left direction t
  | carbon => simpa only [component, peer, add_comm] using fieldAlong_hasDerivAt terms left direction t

theorem fieldDifference_le {model : Model} (stability : Checked model) (axis : State)
    {left right : RealPoint} (leftInside : model.inDomain left) (rightInside : model.inDomain right)
    {sign result : ℝ} (unit : |sign| = 1) (nonnegative : 0 ≤ result)
    (active : sign * component axis (right - left) = scale model axis * result)
    (bounded : ∀ i, |component i (right - left)| ≤ scale model i * result) :
    sign * (component axis (model.rhsReal right) - component axis (model.rhsReal left)) ≤
      (upper model : ℝ) * scale model axis * result := by
  let terms := equation model axis
  let direction := right - left
  let point := line left direction
  let diag := fun t => partialValue terms axis (point t)
  let other := fun t => partialValue terms (peer axis) (point t)
  let value := fun t => field terms (point t)
  let derivative := fun t => diag t * component axis direction + other t * component (peer axis) direction
  have derives (t : ℝ) : HasDerivAt value (derivative t) t := field_line_deriv terms axis left direction t
  obtain ⟨t, inside, secant⟩ := exists_hasDerivAt_eq_slope value derivative (by norm_num : (0 : ℝ) < 1)
    (fun t _ => (derives t).continuousAt.continuousWithinAt) (fun t _ => derives t)
  have box : model.inDomain (point t) := chord_inDomain leftInside rightInside ⟨inside.1.le, inside.2.le⟩
  have rows : diag t + |other t| * scale model (peer axis) / scale model axis ≤ (upper model : ℝ) := by
    cases axis with
    | water => exact (stability.row_bounds box).1
    | carbon => exact (stability.row_bounds box).2
  have positive := scale_pos stability axis
  have row := mul_le_mul_of_nonneg_right rows positive.le
  rw [add_mul, div_mul_cancel₀ _ positive.ne'] at row
  have atActive : sign * (diag t * component axis direction) = diag t * (scale model axis * result) := by
    rw [← active]
    ring
  have off : sign * (other t * component (peer axis) direction) ≤ |other t| * (scale model (peer axis) * result) := by
    calc
      _ ≤ |sign * (other t * component (peer axis) direction)| := le_abs_self _
      _ = |other t| * |component (peer axis) direction| := by rw [abs_mul, unit, one_mul, abs_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (bounded (peer axis)) (abs_nonneg _)
  have peak : sign * derivative t ≤ (upper model : ℝ) * scale model axis * result := by
    dsimp only [derivative]
    rw [mul_add, atActive]
    exact (add_le_add_left off _).trans (by
      rw [← mul_assoc (diag t), ← mul_assoc |other t|, ← add_mul]
      exact mul_le_mul_of_nonneg_right row nonnegative)
  have zero : point 0 = left := by simp [point, line]
  have one : point 1 = right := by
    apply Prod.ext <;> simp [point, line, direction, Prod.fst_sub, Prod.snd_sub]
  rw [show derivative t = component axis (model.rhsReal right) - component axis (model.rhsReal left) by
    simpa only [value, terms, zero, one, field_component, sub_zero, div_one] using secant] at peak
  exact peak

def comparison (rate defect incoming time : ℝ) : ℝ :=
  if rate = 0 then incoming + defect * time else
    (incoming + defect / rate) * Real.exp (rate * time) - defect / rate

@[simp] theorem comparison_zero (rate defect incoming : ℝ) : comparison rate defect incoming 0 = incoming := by
  by_cases zero : rate = 0 <;> simp [comparison, zero]

theorem comparison_hasDerivAt (rate defect incoming time : ℝ) :
    HasDerivAt (comparison rate defect incoming) (rate * comparison rate defect incoming time + defect) time := by
  by_cases zero : rate = 0
  · subst rate
    have linear : comparison 0 defect incoming = fun t => incoming + defect * t := by
      funext t
      simp [comparison]
    rw [linear, zero_mul, zero_add]
    simpa only [id_eq, mul_one] using
      (((hasDerivAt_id time).const_mul defect).const_add incoming)
  · have exponential : HasDerivAt (fun t => Real.exp (rate * t)) (Real.exp (rate * time) * rate) time := by
      simpa only [mul_one] using ((hasDerivAt_id time).const_mul rate).exp
    unfold comparison
    simp only [if_neg zero]
    convert (exponential.const_mul (incoming + defect / rate)).sub_const (defect / rate) using 1
    field_simp [zero]
    ring

private theorem component_continuousOn {path : ℝ → RealPoint} {domain : Set ℝ}
    (cont : ContinuousOn path domain) (axis : State) : ContinuousOn (fun t => component axis (path t)) domain := by
  cases axis with
  | water => exact cont.fst
  | carbon => exact cont.snd

private theorem component_derivative {path : ℝ → RealPoint} {velocity : RealPoint} {time : ℝ} {domain : Set ℝ}
    (derivative : HasDerivWithinAt path velocity domain time) (axis : State) :
    HasDerivWithinAt (fun t => component axis (path t)) (component axis velocity) domain time := by
  cases axis with
  | water => exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt time derivative
  | carbon => exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt time derivative

private theorem field_continuousOn {path : ℝ → RealPoint} {domain : Set ℝ}
    (cont : ContinuousOn path domain) (terms : List Term) : ContinuousOn (fun t => field terms (path t)) domain := by
  induction terms with
  | nil => exact continuousOn_const
  | cons term rest ih =>
    have water := cont.fst.pow term.waterPower
    have carbon := cont.snd.pow term.carbonPower
    have coefficient : ContinuousOn (fun _ : ℝ => (term.coefficient : ℝ)) domain := continuousOn_const
    have termCont := (coefficient.mul water).mul carbon
    simpa only [field, List.map_cons, List.sum_cons, Term.evalReal] using termCont.add ih

private theorem sign_choice (x : ℝ) :
    let sign : ℝ := if 0 ≤ x then 1 else -1
    |sign| = 1 ∧ sign * x = |x| := by
  by_cases h : 0 ≤ x
  · simp [h, abs_of_nonneg h]
  · simp [h, abs_of_neg (lt_of_not_ge h)]

/-- Continuous comparison for both physical coordinates while the solution and
candidate belong to the original box. The signed rate remains valid for damping. -/
theorem weighted_error_comparison {model : Model} (stability : Checked model)
    (solution reference : ℝ → RealPoint) (velocity : RealPoint) (duration incoming defect : ℝ)
    (solutionContinuous : ContinuousOn solution (Icc 0 duration))
    (referenceContinuous : ContinuousOn reference (Icc 0 duration))
    (solutionDerivative : ∀ t ∈ Ioo 0 duration,
      HasDerivWithinAt solution (model.rhsReal (solution t)) (Ioi t) t)
    (referenceDerivative : ∀ t ∈ Ioo 0 duration,
      HasDerivWithinAt reference velocity (Ioi t) t)
    (solutionInside : ∀ t ∈ Icc 0 duration, model.inDomain (solution t))
    (referenceInside : ∀ t ∈ Icc 0 duration, model.inDomain (reference t))
    (start : ∀ i, |component i (solution 0 - reference 0)| ≤ scale model i * incoming)
    (residual : ∀ i t, t ∈ Icc 0 duration →
      |component i (velocity - model.rhsReal (reference t))| ≤ scale model i * defect)
    (i : State) (u : ℝ) (inTime : u ∈ Icc 0 duration) :
    |component i (solution u - reference u)| ≤
      scale model i * comparison (upper model : ℝ) defect incoming u := by
  let rate : ℝ := upper model
  let weight := fun t => Real.exp (-rate * t)
  let envelope := comparison rate defect incoming
  let error := fun i t => component i (solution t) - component i (reference t)
  let scaled := fun i t => |error i t| / scale model i
  let admissible := {ε : ℝ | weight u * (scaled i u - envelope u) ≤ ε * u}
  have weightPos (t : ℝ) : 0 < weight t := Real.exp_pos _
  have envelopeDeriv (t : ℝ) : HasDerivAt envelope (rate * envelope t + defect) t :=
    comparison_hasDerivAt _ _ _ _
  have cEnvelope : Continuous envelope := continuous_iff_continuousAt.mpr fun t => (envelopeDeriv t).continuousAt
  have cWeight : Continuous weight := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have closed : IsClosed admissible := isClosed_le continuous_const (continuous_id.mul continuous_const)
  have initial (j : State) : scaled j 0 ≤ incoming := (div_le_iff₀ (scale_pos stability j)).mpr (by
    have opening := start j
    rw [component_sub] at opening
    simpa only [error, mul_comm incoming] using opening)
  have everyPositive : Ioi (0 : ℝ) ⊆ admissible := by
    intro ε positive
    change 0 < ε at positive
    let excess := fun j t => weight t * (scaled j t - envelope t) - ε * t
    have cError (j : State) : ContinuousOn (error j) (Icc 0 duration) :=
      (component_continuousOn solutionContinuous j).sub (component_continuousOn referenceContinuous j)
    have cExcess (j : State) : ContinuousOn (excess j) (Icc 0 u) := by
      have cScaled := ((cError j).mono (Icc_subset_Icc_right inTime.2)).abs.div_const (scale model j)
      exact (cWeight.continuousOn.mul (cScaled.sub cEnvelope.continuousOn)).sub
        (continuous_const.mul continuous_id).continuousOn
    choose time member localMax using fun j => isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr inTime.1) (cExcess j)
    obtain ⟨j, _, largest⟩ := Finset.exists_max_image (Finset.univ : Finset State)
      (fun k => excess k (time k)) ⟨i, Finset.mem_univ _⟩
    let t := time j
    have ht : t ∈ Icc 0 u := member j
    have inFull : Icc 0 t ⊆ Icc 0 duration := Icc_subset_Icc_right (ht.2.trans inTime.2)
    have tFull : t ∈ Icc 0 duration := inFull ⟨ht.1, le_rfl⟩
    have dominates (k : State) (v : ℝ) (hv : v ∈ Icc 0 u) : excess k v ≤ excess j t :=
      (isMaxOn_iff.mp (localMax k) v hv).trans (largest k (Finset.mem_univ k))
    suffices below : excess j t ≤ 0 by
      change weight u * (scaled i u - envelope u) ≤ ε * u
      exact sub_nonpos.mp ((dominates i u ⟨inTime.1, le_rfl⟩).trans below)
    apply le_of_not_gt
    intro exceeds
    have tpos : 0 < t := lt_of_le_of_ne ht.1 (by
      intro zero
      rw [← zero] at exceeds
      have atZero : excess j 0 ≤ 0 := by
        simpa [excess, weight, envelope] using sub_nonpos.mpr (initial j)
      exact exceeds.not_ge atZero)
    let sign : ℝ := if 0 ≤ error j t then 1 else -1
    have unit : |sign| = 1 := (sign_choice (error j t)).1
    have signed : sign * error j t = |error j t| := (sign_choice (error j t)).2
    have active : sign * error j t = scale model j * scaled j t := by
      rw [signed]
      change |error j t| = scale model j * (|error j t| / scale model j)
      rw [mul_comm (scale model j), div_mul_cancel₀ _ (scale_pos stability j).ne']
    have allAt (k : State) : |error k t| ≤ scale model k * scaled j t := by
      have ordered : scaled k t ≤ scaled j t := by
        apply le_of_not_gt
        intro greater
        have strict := mul_lt_mul_of_pos_left (sub_lt_sub_right greater (envelope t)) (weightPos t)
        exact (not_lt_of_ge (dominates k t ht)) (sub_lt_sub_right strict (ε * t))
      simpa only [mul_comm (scale model k)] using (div_le_iff₀ (scale_pos stability k)).mp ordered
    let signedExcess := fun v => weight v * (sign * error j v / scale model j - envelope v) - ε * v
    have maximum (a : ℝ) (ha : a ∈ Icc 0 t) : signedExcess a ≤ signedExcess t := by
      have signle : sign * error j a ≤ |error j a| := by
        calc
          _ ≤ |sign * error j a| := le_abs_self _
          _ = _ := by rw [abs_mul, unit, one_mul]
      have left : signedExcess a ≤ excess j a := sub_le_sub_right
        (mul_le_mul_of_nonneg_left (sub_le_sub_right (div_le_div_of_nonneg_right signle (scale_pos stability j).le) _)
          (weightPos a).le) _
      have atActive : excess j t = signedExcess t := by simp only [excess, scaled, signedExcess, signed]
      exact left.trans ((dominates j a ⟨ha.1, ha.2.trans ht.2⟩).trans_eq atActive)
    let flux := fun v => component j (model.rhsReal (solution v)) - component j velocity
    let derivative := fun v =>
      weight v * (-rate) * (sign * error j v / scale model j - envelope v) +
        weight v * (sign * flux v / scale model j - (rate * envelope v + defect)) - ε
    have cSignedError : ContinuousOn (fun v => sign * error j v / scale model j) (Icc 0 t) :=
      (continuousOn_const.mul ((cError j).mono inFull)).div_const _
    have cSigned : ContinuousOn signedExcess (Icc 0 t) :=
      (cWeight.continuousOn.mul (cSignedError.sub cEnvelope.continuousOn)).sub
        (continuous_const.mul continuous_id).continuousOn
    have cFlux : ContinuousOn flux (Icc 0 t) := by
      simpa only [flux, ← field_component model j] using
        (field_continuousOn (solutionContinuous.mono inFull) (equation model j)).sub
          (continuousOn_const (c := component j velocity))
    have cDeriv : ContinuousOn derivative (Icc 0 t) := by
      have signedFlux : ContinuousOn (fun v => sign * flux v / scale model j) (Icc 0 t) :=
        (continuousOn_const.mul cFlux).div_const _
      have envelopeRate : ContinuousOn (fun v => rate * envelope v + defect) (Icc 0 t) :=
        (continuousOn_const.mul cEnvelope.continuousOn).add continuousOn_const
      exact (((cWeight.continuousOn.mul continuousOn_const).mul (cSignedError.sub cEnvelope.continuousOn)).add
        (cWeight.continuousOn.mul (signedFlux.sub envelopeRate))).sub continuousOn_const
    have derives (v : ℝ) (hv : v ∈ Ioo 0 t) : HasDerivWithinAt signedExcess (derivative v) (Ioi v) v := by
      have full : v ∈ Ioo 0 duration := ⟨hv.1, hv.2.trans_le tFull.2⟩
      have wderiv : HasDerivAt weight (weight v * (-rate)) v := by
        simpa only [weight, mul_one] using ((hasDerivAt_id v).const_mul (-rate)).exp
      have ederiv : HasDerivWithinAt (error j) (flux v) (Ioi v) v :=
        (component_derivative (solutionDerivative v full) j).sub (component_derivative (referenceDerivative v full) j)
      have weighted := wderiv.hasDerivWithinAt.mul
        (((ederiv.const_mul sign).div_const (scale model j)).sub (envelopeDeriv v).hasDerivWithinAt)
      simpa only [signedExcess, derivative, mul_one] using
        weighted.sub ((hasDerivAt_id v).const_mul ε).hasDerivWithinAt
    have increment (a : ℝ) (ha : a ∈ Icc 0 t) : signedExcess t - signedExcess a = ∫ v in a..t, derivative v := by
      have domain := Icc_subset_Icc_left (b := t) ha.1
      exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ha.2 (cSigned.mono domain)
        (fun v hv => derives v ⟨ha.1.trans_lt hv.1, hv.2⟩)
        ((cDeriv.mono domain).intervalIntegrable_of_Icc ha.2)).symm
    have atMaximum := GeoLean.UQ.CoupledFlowCalculus.velocity_at_max tpos cDeriv increment maximum
    have field := fieldDifference_le stability j (referenceInside t tFull) (solutionInside t tFull)
      unit (div_nonneg (abs_nonneg _) (scale_pos stability j).le)
      (by simpa only [component_sub, error] using active)
      (fun k => by simpa only [component_sub, error] using allAt k)
    have defectSign : sign * (component j (model.rhsReal (reference t)) - component j velocity) ≤
        scale model j * defect := by
      calc
        _ ≤ |sign * (component j (model.rhsReal (reference t)) - component j velocity)| := le_abs_self _
        _ = |component j (velocity - model.rhsReal (reference t))| := by
          rw [abs_mul, unit, one_mul, component_sub, abs_sub_comm]
        _ ≤ _ := residual j t tFull
    have relative : sign * flux t / scale model j ≤ rate * scaled j t + defect := by
      apply (div_le_iff₀ (scale_pos stability j)).mpr
      dsimp only [flux]
      change sign * (component j (model.rhsReal (solution t)) - component j (model.rhsReal (reference t))) ≤
        rate * scale model j * scaled j t at field
      nlinarith only [field, defectSign]
    change 0 ≤ weight t * (-rate) * (sign * error j t / scale model j - envelope t) +
      weight t * (sign * flux t / scale model j - (rate * envelope t + defect)) - ε at atMaximum
    rw [signed] at atMaximum
    change 0 ≤ weight t * (-rate) * (scaled j t - envelope t) +
      weight t * (sign * flux t / scale model j - (rate * envelope t + defect)) - ε at atMaximum
    have weighted := mul_le_mul_of_nonneg_left relative (weightPos t).le
    nlinarith only [atMaximum, weighted, positive]
  have zero : (0 : ℝ) ∈ admissible := (closure_minimal everyPositive closed) (by simp [closure_Ioi])
  change weight u * (scaled i u - envelope u) ≤ 0 * u at zero
  have relative : scaled i u ≤ envelope u := by
    apply le_of_not_gt
    intro greater
    exact (mul_pos (weightPos u) (sub_pos.mpr greater)).not_ge (by simpa only [zero_mul] using zero)
  simpa only [component_sub, error, scale, envelope, rate, mul_comm (envelope u)] using
    (div_le_iff₀ (scale_pos stability i)).mp relative

open GeoLean.Coupling.WaterCarbonFeedbackDefect (Defects candidate candidate_deriv slope weightedRadius)
open GeoLean.Coupling.WaterCarbonFeedbackRuns (Point)

def segmentReference (segment : Segment) (elapsed : ℝ) : RealPoint :=
  candidate segment (elapsed + (segment.interval.1 : ℝ))

private theorem segmentReference_deriv (segment : Segment) (elapsed : ℝ) :
    HasDerivAt (segmentReference segment) (Point.real (slope segment)) elapsed := by
  have translated : HasDerivAt (fun t : ℝ => t + (segment.interval.1 : ℝ)) 1 elapsed := by
    simpa only [id_eq] using (hasDerivAt_id elapsed).add_const (segment.interval.1 : ℝ)
  simpa only [segmentReference, Function.comp_def, one_smul] using
    (candidate_deriv segment (elapsed + (segment.interval.1 : ℝ))).scomp elapsed translated

theorem segment_error_comparison {model : Model} {segment : Segment} (stability : Checked model)
    (defects : Defects model segment) (solution : ℝ → RealPoint) (duration incoming : ℝ)
    (length : duration ≤ (segment.interval.2 : ℝ) - segment.interval.1)
    (cont : ContinuousOn solution (Icc 0 duration))
    (derivative : ∀ t ∈ Ioo 0 duration, HasDerivWithinAt solution (model.rhsReal (solution t)) (Ioi t) t)
    (inside : ∀ t ∈ Icc 0 duration, model.inDomain (solution t))
    (referenceInside : ∀ t ∈ Icc 0 duration, model.inDomain (segmentReference segment t))
    (start : ∀ i, |component i (solution 0 - segmentReference segment 0)| ≤ scale model i * incoming)
    (i : State) (u : ℝ) (inTime : u ∈ Icc 0 duration) :
    |component i (solution u - segmentReference segment u)| ≤ scale model i *
      comparison (upper model : ℝ) (weightedRadius model defects.radii : ℝ) incoming u := by
  have cReference : ContinuousOn (segmentReference segment) (Icc 0 duration) :=
    (continuous_iff_continuousAt.mpr fun t => (segmentReference_deriv segment t).continuousAt).continuousOn
  have residual (axis : State) (t : ℝ) (ht : t ∈ Icc 0 duration) :
      |component axis (Point.real (slope segment) - model.rhsReal (segmentReference segment t))| ≤
        scale model axis * (weightedRadius model defects.radii : ℝ) := by
    have actual : t + (segment.interval.1 : ℝ) ∈ Icc (segment.interval.1 : ℝ) (segment.interval.2 : ℝ) :=
      ⟨by linarith only [ht.1], by linarith only [ht.2, length]⟩
    have bound := defects.weighted_sound stability.waterScale stability.carbonScale actual
    cases axis with
    | water => simpa only [component_sub, scale, component, segmentReference, Point.real, Rat.cast_mul, mul_comm] using bound.1
    | carbon => simpa only [component_sub, scale, component, segmentReference, Point.real, Rat.cast_mul, mul_comm] using bound.2
  exact weighted_error_comparison stability solution (segmentReference segment) (Point.real (slope segment))
    duration incoming (weightedRadius model defects.radii : ℝ) cont cReference derivative
    (fun t _ => (segmentReference_deriv segment t).hasDerivWithinAt) inside referenceInside start residual i u inTime

end
end GeoLean.Coupling.WaterCarbonFeedbackComparison

import GeoLean.Dynamics.DissipativeDecay
import GeoLean.General.ScientificTypes

/-! Exact duration weighting across one independently selected regime change. -/
namespace GeoLean.Dynamics.RegimeWindowStatistics

open MeasureTheory

def weightedMean {Scalar : Type*} [Field Scalar]
    (leftDuration rightDuration left right : Scalar) : Scalar :=
  (leftDuration * left + rightDuration * right) / (leftDuration + rightDuration)

noncomputable def integralMean (response : ℝ → ℝ) (start finish : ℝ) : ℝ :=
  (∫ t in start..finish, response t) / (finish - start)

/-- The two local means compose even when the response jumps at the boundary. -/
theorem integralMean_adjacent {response : ℝ → ℝ} {start change finish : ℝ}
    (before : start < change) (after : change < finish)
    (before_integrable : IntervalIntegrable response volume start change)
    (after_integrable : IntervalIntegrable response volume change finish) :
    integralMean response start finish =
      weightedMean (change - start) (finish - change)
        (integralMean response start change) (integralMean response change finish) := by
  have left : change - start ≠ 0 := (sub_pos.mpr before).ne'
  have right : finish - change ≠ 0 := (sub_pos.mpr after).ne'
  have whole : finish - start ≠ 0 := (sub_pos.mpr (before.trans after)).ne'
  unfold integralMean weightedMean
  rw [← intervalIntegral.integral_add_adjacent_intervals before_integrable after_integrable,
    show change - start + (finish - change) = finish - start by ring]
  field_simp [left, right, whole]

theorem weightedMean_error {leftDuration rightDuration left right leftCenter rightCenter
    leftRadius rightRadius : ℝ}
    (left_positive : 0 < leftDuration) (right_positive : 0 < rightDuration)
    (left_error : |left - leftCenter| ≤ leftRadius) (right_error : |right - rightCenter| ≤ rightRadius) :
    |weightedMean leftDuration rightDuration left right -
      weightedMean leftDuration rightDuration leftCenter rightCenter| ≤
      weightedMean leftDuration rightDuration leftRadius rightRadius := by
  have decomposition :
      weightedMean leftDuration rightDuration left right -
        weightedMean leftDuration rightDuration leftCenter rightCenter =
      (leftDuration * (left - leftCenter) + rightDuration * (right - rightCenter)) /
          (leftDuration + rightDuration) := by
    unfold weightedMean
    rw [← sub_div]
    congr 1
    ring
  rw [decomposition, abs_div, abs_of_pos (add_pos left_positive right_positive)]
  apply div_le_div_of_nonneg_right _ (add_nonneg left_positive.le right_positive.le)
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_pos left_positive, abs_of_pos right_positive]
  exact add_le_add (mul_le_mul_of_nonneg_left left_error left_positive.le)
    (mul_le_mul_of_nonneg_left right_error right_positive.le)

theorem adjacent_window_enclosure {response : ℝ → ℝ} {start change finish beforeCenter afterCenter
    beforeRadius afterRadius : ℝ}
    (before : start < change) (after : change < finish)
    (before_integrable : IntervalIntegrable response volume start change)
    (after_integrable : IntervalIntegrable response volume change finish)
    (left : |integralMean response start change - beforeCenter| ≤ beforeRadius)
    (right : |integralMean response change finish - afterCenter| ≤ afterRadius) :
    |integralMean response start finish -
      weightedMean (change - start) (finish - change) beforeCenter afterCenter| ≤
      weightedMean (change - start) (finish - change) beforeRadius afterRadius := by
  rw [integralMean_adjacent before after before_integrable after_integrable]
  exact weightedMean_error (sub_pos.mpr before) (sub_pos.mpr after) left right

open GeoLean.General (SourceIndex)
open GeoLean.Dynamics.DissipativeDecay (exponential_average)

structure Regime where
  lawSource : SourceIndex
  origin : ℚ
  supportFinish : ℚ
  start : ℚ
  finish : ℚ
  center : ℚ
  scale : ℚ
  initialRadius : ℚ
  margin : ℚ
  discretizationBias : ℚ
  deriving DecidableEq

def Regime.duration (regime : Regime) : ℚ := regime.finish - regime.start
def Regime.elapsedStart (regime : Regime) : ℚ := regime.start - regime.origin
def Regime.elapsedFinish (regime : Regime) : ℚ := regime.finish - regime.origin

def Regime.Valid (regime : Regime) : Prop :=
  regime.origin ≤ regime.start ∧ regime.start < regime.finish ∧ regime.finish ≤ regime.supportFinish ∧
    0 < regime.scale ∧ 0 ≤ regime.initialRadius ∧ 0 < regime.margin ∧ 0 ≤ regime.discretizationBias

instance (regime : Regime) : Decidable regime.Valid := by
  unfold Regime.Valid
  infer_instance

def Regime.spinUp (regime : Regime) : ℚ :=
  1 / (1 + regime.margin * regime.elapsedStart)

def Regime.averaging (regime : Regime) : ℚ :=
  min 1 (1 / (regime.margin * regime.duration))

def Regime.transient (regime : Regime) : ℚ :=
  regime.scale * regime.initialRadius * regime.spinUp * regime.averaging

noncomputable def Regime.elapsedSignal (regime : Regime) (initial : ℝ) (time : ℝ) : ℝ :=
  (regime.center : ℝ) + (initial - (regime.center : ℝ)) * Real.exp (-((regime.margin : ℝ) * time))

theorem Regime.elapsedSignal_solves (regime : Regime) (initial time : ℝ) :
    regime.elapsedSignal initial 0 = initial ∧
    HasDerivAt (regime.elapsedSignal initial)
      (-((regime.margin : ℝ) * (regime.elapsedSignal initial time - (regime.center : ℝ)))) time := by
  constructor
  · simp [Regime.elapsedSignal]
  · have exponential := ((hasDerivAt_id time).const_mul (-(regime.margin : ℝ))).exp
    have solution := (exponential.const_mul (initial - (regime.center : ℝ))).const_add (regime.center : ℝ)
    convert solution using 1
    · funext x
      simp [Regime.elapsedSignal]
    · simp [Regime.elapsedSignal]
      ring

theorem Regime.dissipative_mean {regime : Regime} (valid : regime.Valid) (initial : ℝ)
    (initial_error : |initial - (regime.center : ℝ)| ≤ (regime.scale : ℝ) * (regime.initialRadius : ℝ)) :
    |integralMean (regime.elapsedSignal initial) (regime.elapsedStart : ℝ) (regime.elapsedFinish : ℝ) -
      (regime.center : ℝ)| ≤ (regime.transient : ℝ) := by
  obtain ⟨origin, ordered, _, _, _, damping, _⟩ := valid
  let start := (regime.elapsedStart : ℝ)
  let finishTime := (regime.elapsedFinish : ℝ)
  let k := (regime.margin : ℝ)
  let kernel := fun t : ℝ => Real.exp (-(k * t))
  have nonnegative : 0 ≤ (regime.elapsedStart : ℝ) := by
    exact_mod_cast (show 0 ≤ regime.elapsedStart from sub_nonneg.mpr origin)
  have increasing : (regime.elapsedStart : ℝ) < (regime.elapsedFinish : ℝ) := by
    exact_mod_cast (show regime.elapsedStart < regime.elapsedFinish from sub_lt_sub_right ordered regime.origin)
  have positive : 0 < k := by
    change 0 < (regime.margin : ℝ)
    exact_mod_cast damping
  have width : 0 < finishTime - start := sub_pos.mpr increasing
  have continuous : Continuous kernel := by dsimp [kernel]; fun_prop
  have integral_nonnegative : 0 ≤ ∫ t in start..finishTime, kernel t :=
    intervalIntegral.integral_nonneg increasing.le (fun t _ => (Real.exp_pos (-(k * t))).le)
  have mean_nonnegative : 0 ≤ (∫ t in start..finishTime, kernel t) / (finishTime - start) :=
    div_nonneg integral_nonnegative width.le
  have expansion : integralMean (regime.elapsedSignal initial) start finishTime - (regime.center : ℝ) =
      (initial - (regime.center : ℝ)) * ((∫ t in start..finishTime, kernel t) / (finishTime - start)) := by
    unfold integralMean
    change (∫ t in start..finishTime, (regime.center : ℝ) +
      (initial - (regime.center : ℝ)) * kernel t) / (finishTime - start) - (regime.center : ℝ) = _
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((continuous_const.mul continuous).intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul]
    field_simp [width.ne']
    ring
  have span : (regime.elapsedFinish : ℝ) - (regime.elapsedStart : ℝ) = (regime.duration : ℝ) := by
    unfold Regime.elapsedFinish Regime.elapsedStart Regime.duration
    push_cast
    ring
  have estimate := exponential_average k start finishTime positive nonnegative increasing
  have factor_nonnegative := mean_nonnegative.trans estimate
  rw [expansion, abs_mul, abs_of_nonneg mean_nonnegative]
  calc
    _ ≤ |initial - (regime.center : ℝ)| *
        ((1 / (1 + k * start)) * min 1 (1 / (k * (finishTime - start)))) :=
      mul_le_mul_of_nonneg_left estimate (abs_nonneg _)
    _ ≤ (regime.scale : ℝ) * (regime.initialRadius : ℝ) *
        ((1 / (1 + k * start)) * min 1 (1 / (k * (finishTime - start)))) :=
      mul_le_mul_of_nonneg_right initial_error factor_nonnegative
    _ = _ := by
      dsimp only [start, finishTime, k]
      rw [span]
      simp only [Regime.transient, Regime.spinUp, Regime.averaging, Rat.cast_mul, Rat.cast_div,
        Rat.cast_add, Rat.cast_one, Rat.cast_min, mul_assoc]

theorem integralMean_shift (signal : ℝ → ℝ) (start finish origin : ℝ) :
    integralMean (fun t => signal (t - origin)) start finish =
      integralMean signal (start - origin) (finish - origin) := by
  unfold integralMean
  rw [intervalIntegral.integral_comp_sub_right, show finish - origin - (start - origin) = finish - start by ring]

noncomputable def Regime.physicalSignal (regime : Regime) (initial : ℝ) (time : ℝ) : ℝ :=
  regime.elapsedSignal initial (time - (regime.origin : ℝ))

theorem Regime.physical_mean {regime : Regime} (valid : regime.Valid) (initial : ℝ)
    (initial_error : |initial - (regime.center : ℝ)| ≤ (regime.scale : ℝ) * (regime.initialRadius : ℝ)) :
    |integralMean (regime.physicalSignal initial) (regime.start : ℝ) (regime.finish : ℝ) -
      (regime.center : ℝ)| ≤ (regime.transient : ℝ) := by
  unfold Regime.physicalSignal
  rw [integralMean_shift]
  simpa only [Regime.elapsedStart, Regime.elapsedFinish, Rat.cast_sub] using regime.dissipative_mean valid
    initial initial_error

def Regime.radius (regime : Regime) : ℚ := regime.transient + regime.discretizationBias

structure Regime.MeanEvidence (regime : Regime) (response : ℝ → ℝ) : Prop where
  integrable : IntervalIntegrable response volume (regime.start : ℝ) (regime.finish : ℝ)
  mean_enclosure : |integralMean response (regime.start : ℝ) (regime.finish : ℝ) -
    (regime.center : ℝ)| ≤ (regime.radius : ℝ)

/-- The comparison with the physical response uses an independently justified
bias over this same absolute interval. It is retained in addition to spin-up. -/
theorem Regime.with_bias {regime : Regime} (valid : regime.Valid) (initial : ℝ) (response : ℝ → ℝ)
    (initial_error : |initial - (regime.center : ℝ)| ≤ (regime.scale : ℝ) * (regime.initialRadius : ℝ))
    (integrable : IntervalIntegrable response volume (regime.start : ℝ) (regime.finish : ℝ))
    (bias : |integralMean response (regime.start : ℝ) (regime.finish : ℝ) -
      integralMean (regime.physicalSignal initial) (regime.start : ℝ) (regime.finish : ℝ)| ≤
      (regime.discretizationBias : ℝ)) :
    regime.MeanEvidence response := by
  refine ⟨integrable, ?_⟩
  have combined := (abs_sub_le
    (integralMean response (regime.start : ℝ) (regime.finish : ℝ))
    (integralMean (regime.physicalSignal initial) (regime.start : ℝ) (regime.finish : ℝ))
    (regime.center : ℝ)).trans (add_le_add bias (regime.physical_mean valid initial initial_error))
  simpa only [Regime.radius, Rat.cast_add, add_comm] using combined

theorem weightedMean_cast (leftDuration rightDuration left right : ℚ) :
    ((weightedMean leftDuration rightDuration left right : ℚ) : ℝ) =
      weightedMean (leftDuration : ℝ) (rightDuration : ℝ) (left : ℝ) (right : ℝ) := by
  simp only [weightedMean, Rat.cast_div, Rat.cast_add, Rat.cast_mul]

structure Window where
  clock : SourceIndex
  response : SourceIndex
  before : Regime
  after : Regime
  deriving DecidableEq

def Window.Valid (window : Window) : Prop :=
  window.before.Valid ∧ window.after.Valid ∧ window.before.finish = window.after.start ∧
    window.after.origin = window.after.start

instance (window : Window) : Decidable window.Valid := by
  unfold Window.Valid
  infer_instance

structure MeanReport where
  center : ℚ
  transient : ℚ
  discretization : ℚ
  deriving DecidableEq

def MeanReport.radius (report : MeanReport) : ℚ := report.transient + report.discretization

def Window.report (window : Window) : MeanReport :=
  let combine := weightedMean window.before.duration window.after.duration
  ⟨combine window.before.center window.after.center,
    combine window.before.transient window.after.transient,
    combine window.before.discretizationBias window.after.discretizationBias⟩

theorem Window.radius_exact (window : Window) :
    window.report.radius =
      weightedMean window.before.duration window.after.duration window.before.radius window.after.radius := by
  simp only [Window.report, MeanReport.radius, weightedMean, Regime.radius]
  rw [← add_div]
  congr 1
  ring

theorem Window.encloses {window : Window} (valid : window.Valid) (response : ℝ → ℝ)
    (left : window.before.MeanEvidence response) (right : window.after.MeanEvidence response) :
    |integralMean response (window.before.start : ℝ) (window.after.finish : ℝ) -
      (window.report.center : ℝ)| ≤ (window.report.radius : ℝ) := by
  have first := valid.1.2.1
  have second := valid.2.1.2.1
  have join : (window.before.finish : ℝ) = (window.after.start : ℝ) := by
    exact_mod_cast valid.2.2.1
  have before : (window.before.start : ℝ) < (window.before.finish : ℝ) := by exact_mod_cast first
  have after : (window.before.finish : ℝ) < (window.after.finish : ℝ) := by
    rw [join]
    exact_mod_cast second
  have right_integrable : IntervalIntegrable response volume (window.before.finish : ℝ) (window.after.finish : ℝ) :=
    join ▸ right.integrable
  have right_bound : |integralMean response (window.before.finish : ℝ) (window.after.finish : ℝ) -
      (window.after.center : ℝ)| ≤ (window.after.radius : ℝ) := by
    rw [join]
    exact right.mean_enclosure
  have bound := adjacent_window_enclosure before after left.integrable right_integrable
    left.mean_enclosure right_bound
  rw [window.radius_exact, weightedMean_cast]
  simp only [Window.report, weightedMean_cast, Regime.duration, Rat.cast_sub]
  rw [← join]
  exact bound

inductive Failure where
  | originalMismatch
  | unsupportedRegime
  | reportMismatch
  | accuracyExceeded
  | targetKindMismatch
  deriving DecidableEq, Repr

structure CheckedWindow (selected submitted : Window) (reported : MeanReport) (maximumRadius : ℚ) : Type where
  originals : submitted = selected
  valid : selected.Valid
  computed : reported = selected.report
  useful : reported.radius ≤ maximumRadius

def CheckedWindow.check (selected submitted : Window) (reported : MeanReport) (maximumRadius : ℚ) :
    Except Failure (CheckedWindow selected submitted reported maximumRadius) :=
  if originals : submitted = selected then
    if valid : selected.Valid then
      if computed : reported = selected.report then
        if useful : reported.radius ≤ maximumRadius then .ok ⟨originals, valid, computed, useful⟩
        else .error .accuracyExceeded
      else .error .reportMismatch
    else .error .unsupportedRegime
  else .error .originalMismatch

theorem CheckedWindow.physical_mean {selected submitted reported maximumRadius}
    (certificate : CheckedWindow selected submitted reported maximumRadius) (response : ℝ → ℝ)
    (left : selected.before.MeanEvidence response) (right : selected.after.MeanEvidence response) :
    |integralMean response (selected.before.start : ℝ) (selected.after.finish : ℝ) -
      (reported.center : ℝ)| ≤ (reported.radius : ℝ) ∧ (reported.radius : ℝ) ≤ (maximumRadius : ℝ) := by
  constructor
  · rw [certificate.computed]
    exact selected.encloses certificate.valid response left right
  · exact_mod_cast certificate.useful

def Regime.pointRadius (regime : Regime) (time : ℚ) : ℚ :=
  regime.scale * regime.initialRadius / (1 + regime.margin * (time - regime.origin))

theorem Regime.point_error {regime : Regime} (valid : regime.Valid) (initial : ℝ) (time : ℚ)
    (afterOrigin : regime.origin ≤ time)
    (initial_error : |initial - (regime.center : ℝ)| ≤ (regime.scale : ℝ) * (regime.initialRadius : ℝ)) :
    |regime.physicalSignal initial (time : ℝ) - (regime.center : ℝ)| ≤ (regime.pointRadius time : ℝ) := by
  let elapsed := (time : ℝ) - (regime.origin : ℝ)
  let argument := (regime.margin : ℝ) * elapsed
  have time_nonnegative : 0 ≤ elapsed := by
    change 0 ≤ (time : ℝ) - (regime.origin : ℝ)
    exact sub_nonneg.mpr (by exact_mod_cast afterOrigin)
  have margin : 0 ≤ (regime.margin : ℝ) := by exact_mod_cast valid.2.2.2.2.2.1.le
  have exp_bound : Real.exp (-argument) ≤ 1 / (1 + argument) := by
    have nonnegative : 0 ≤ argument := mul_nonneg margin time_nonnegative
    have positive : 0 < 1 + argument := by linarith
    have tangent : 1 + argument ≤ Real.exp argument := by linarith [Real.add_one_le_exp argument]
    simpa only [Real.exp_neg, one_div] using one_div_le_one_div_of_le positive tangent
  have centered : regime.physicalSignal initial (time : ℝ) - (regime.center : ℝ) =
      (initial - (regime.center : ℝ)) * Real.exp (-argument) := by
    simp [Regime.physicalSignal, Regime.elapsedSignal, argument, elapsed]
  rw [centered, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ |initial - (regime.center : ℝ)| * (1 / (1 + argument)) :=
      mul_le_mul_of_nonneg_left exp_bound (abs_nonneg _)
    _ ≤ (regime.scale : ℝ) * (regime.initialRadius : ℝ) * (1 / (1 + argument)) :=
      mul_le_mul_of_nonneg_right initial_error ((Real.exp_pos _).le.trans exp_bound)
    _ = _ := by
      simp only [Regime.pointRadius, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_one,
        argument, elapsed, mul_one_div]

structure Band where
  center : ℚ
  radius : ℚ
  deriving DecidableEq

structure Endpoint where
  clock : SourceIndex
  response : SourceIndex
  lawSource : SourceIndex
  time : ℚ
  report : Band
  deriving DecidableEq

def Endpoint.Evidence (endpoint : Endpoint) (response : ℝ → ℝ) : Prop :=
  |response (endpoint.time : ℝ) - (endpoint.report.center : ℝ)| ≤ (endpoint.report.radius : ℝ)

structure Endpoint.MatchesRegime (endpoint : Endpoint) (regime : Regime) (pointBias : ℚ) : Prop where
  law_exact : endpoint.lawSource = regime.lawSource
  before_support_end : endpoint.time ≤ regime.supportFinish
  after_origin : regime.origin ≤ endpoint.time
  center_exact : endpoint.report.center = regime.center
  radius_includes_bias : regime.pointRadius endpoint.time + pointBias ≤ endpoint.report.radius

theorem Endpoint.with_regime {endpoint : Endpoint} {regime : Regime} {pointBias : ℚ}
    (valid : regime.Valid) (selected : endpoint.MatchesRegime regime pointBias)
    (initial : ℝ) (response : ℝ → ℝ)
    (initial_error : |initial - (regime.center : ℝ)| ≤ (regime.scale : ℝ) * (regime.initialRadius : ℝ))
    (bias : |response (endpoint.time : ℝ) - regime.physicalSignal initial (endpoint.time : ℝ)| ≤
      (pointBias : ℝ)) : endpoint.Evidence response := by
  have estimate := regime.point_error valid initial endpoint.time selected.after_origin initial_error
  unfold Endpoint.Evidence
  rw [selected.center_exact]
  have limit : (regime.pointRadius endpoint.time : ℝ) + (pointBias : ℝ) ≤ (endpoint.report.radius : ℝ) := by
    exact_mod_cast selected.radius_includes_bias
  have combined := (abs_sub_le (response (endpoint.time : ℝ))
    (regime.physicalSignal initial (endpoint.time : ℝ)) (regime.center : ℝ)).trans
    (add_le_add bias estimate)
  rw [add_comm] at combined
  exact combined.trans limit

structure BoundaryJump where
  time : ℚ
  before : Endpoint
  after : Endpoint
  deriving DecidableEq

def BoundaryJump.Valid (jump : BoundaryJump) : Prop :=
  jump.before.clock = jump.after.clock ∧ jump.before.response = jump.after.response ∧
    jump.before.time = jump.time ∧ jump.after.time = jump.time ∧
    0 ≤ jump.before.report.radius ∧ 0 ≤ jump.after.report.radius

instance (jump : BoundaryJump) : Decidable jump.Valid := by
  unfold BoundaryJump.Valid
  infer_instance

def BoundaryJump.report (jump : BoundaryJump) : Band :=
  ⟨jump.after.report.center - jump.before.report.center, jump.after.report.radius + jump.before.report.radius⟩

open Filter

structure BoundaryJump.LimitEvidence (jump : BoundaryJump) (response : ℝ → ℝ)
    (before after : ℝ) : Prop where
  left_limit : Tendsto response (nhdsWithin (jump.time : ℝ) (Set.Iio (jump.time : ℝ))) (nhds before)
  right_limit : Tendsto response (nhdsWithin (jump.time : ℝ) (Set.Ioi (jump.time : ℝ))) (nhds after)
  before_bound : |before - (jump.before.report.center : ℝ)| ≤ (jump.before.report.radius : ℝ)
  after_bound : |after - (jump.after.report.center : ℝ)| ≤ (jump.after.report.radius : ℝ)

theorem BoundaryJump.encloses {jump : BoundaryJump} {response : ℝ → ℝ} {before after : ℝ}
    (evidence : jump.LimitEvidence response before after) :
    |(after - before) - (jump.report.center : ℝ)| ≤ (jump.report.radius : ℝ) := by
  simp only [BoundaryJump.report, Rat.cast_sub, Rat.cast_add]
  rw [show after - before - ((jump.after.report.center : ℝ) - (jump.before.report.center : ℝ)) =
    (after - (jump.after.report.center : ℝ)) - (before - (jump.before.report.center : ℝ)) by ring]
  exact (abs_sub _ _).trans (add_le_add evidence.after_bound evidence.before_bound)

inductive Target where
  | mean (window : Window)
  | point (endpoint : Endpoint)
  | jump (transition : BoundaryJump)

inductive Output where
  | mean (report : MeanReport)
  | point (report : Band)
  | jump (report : Band)

structure CheckedBand {Declaration : Type} (selected submitted : Declaration) (admissible : Prop)
    (expected reported : Band) (maximum : ℚ) : Type where
  originals : submitted = selected
  admitted : admissible
  computed : reported = expected
  useful : reported.radius ≤ maximum

private def checkBand {Declaration : Type} [DecidableEq Declaration] (selected submitted : Declaration)
    (admissible : Prop) [Decidable admissible] (expected reported : Band) (maximum : ℚ) :
    Except Failure (CheckedBand selected submitted admissible expected reported maximum) :=
  if originals : submitted = selected then
    if admitted : admissible then
      if computed : reported = expected then
        if useful : reported.radius ≤ maximum then .ok ⟨originals, admitted, computed, useful⟩
        else .error .accuracyExceeded
      else .error .reportMismatch
    else .error .unsupportedRegime
  else .error .originalMismatch

inductive CheckedTarget : Target → Target → Output → ℚ → Type
  | mean {selected submitted reported maximum} :
      CheckedWindow selected submitted reported maximum →
      CheckedTarget (.mean selected) (.mean submitted) (.mean reported) maximum
  | point {selected submitted : Endpoint} {reported maximum} :
      CheckedBand selected submitted (0 ≤ selected.report.radius) selected.report reported maximum →
      CheckedTarget (.point selected) (.point submitted) (.point reported) maximum
  | jump {selected submitted : BoundaryJump} {reported maximum} :
      CheckedBand selected submitted selected.Valid selected.report reported maximum →
      CheckedTarget (.jump selected) (.jump submitted) (.jump reported) maximum

/-- The independently selected target determines both the report format and
the physical evidence required to use the checked result. -/
def check (selected submitted : Target) (reported : Output) (maximum : ℚ) :
    Except Failure (CheckedTarget selected submitted reported maximum) :=
  match selected, submitted, reported with
  | .mean expected, .mean original, .mean report =>
    (CheckedWindow.check expected original report maximum).map CheckedTarget.mean
  | .point expected, .point original, .point report =>
    (checkBand expected original (0 ≤ expected.report.radius) expected.report report maximum)
      |>.map CheckedTarget.point
  | .jump expected, .jump original, .jump report =>
    (checkBand expected original expected.Valid expected.report report maximum).map CheckedTarget.jump
  | _, _, _ => .error .targetKindMismatch

theorem CheckedTarget.mean_enclosure {selected submitted reported maximum}
    (checked : CheckedTarget (.mean selected) (.mean submitted) (.mean reported) maximum)
    (response : ℝ → ℝ) (left : selected.before.MeanEvidence response)
    (right : selected.after.MeanEvidence response) :
    |integralMean response (selected.before.start : ℝ) (selected.after.finish : ℝ) -
      (reported.center : ℝ)| ≤ (reported.radius : ℝ) ∧ (reported.radius : ℝ) ≤ (maximum : ℝ) := by
  cases checked with
  | mean certificate => exact certificate.physical_mean response left right

theorem CheckedTarget.point_enclosure {selected submitted reported maximum} {response : ℝ → ℝ}
    (checked : CheckedTarget (.point selected) (.point submitted) (.point reported) maximum)
    (evidence : selected.Evidence response) :
    |response (selected.time : ℝ) - (reported.center : ℝ)| ≤ (reported.radius : ℝ) ∧
      (reported.radius : ℝ) ≤ (maximum : ℝ) := by
  cases checked with
  | point certificate =>
    constructor
    · rw [certificate.computed]
      exact evidence
    · exact_mod_cast certificate.useful

theorem CheckedTarget.jump_enclosure {selected submitted reported maximum} {response : ℝ → ℝ} {before after : ℝ}
    (checked : CheckedTarget (.jump selected) (.jump submitted) (.jump reported) maximum)
    (evidence : selected.LimitEvidence response before after) :
    |(after - before) - (reported.center : ℝ)| ≤ (reported.radius : ℝ) ∧
      (reported.radius : ℝ) ≤ (maximum : ℝ) := by
  cases checked with
  | jump certificate =>
    constructor
    · rw [certificate.computed]
      exact selected.encloses evidence
    · exact_mod_cast certificate.useful

#print axioms integralMean_adjacent
#print axioms weightedMean_error
#print axioms adjacent_window_enclosure
#print axioms Regime.elapsedSignal_solves
#print axioms Regime.dissipative_mean
#print axioms integralMean_shift
#print axioms Regime.physical_mean
#print axioms Regime.with_bias
#print axioms Window.radius_exact
#print axioms Window.encloses
#print axioms CheckedWindow.physical_mean
#print axioms Regime.point_error
#print axioms Endpoint.with_regime
#print axioms BoundaryJump.encloses
#print axioms CheckedTarget.mean_enclosure
#print axioms CheckedTarget.point_enclosure
#print axioms CheckedTarget.jump_enclosure

end GeoLean.Dynamics.RegimeWindowStatistics

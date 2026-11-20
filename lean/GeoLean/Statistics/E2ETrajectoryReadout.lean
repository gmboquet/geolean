import GeoLean.Dynamics.RegisteredFEMReplay
import GeoLean.Statistics.E2EJointFittedModes

/-! Readout error over the continuous age modes. Restrict each endpoint
comparison to the intersection of an actual microsegment and the mode. -/
namespace GeoLean.Statistics.E2ETrajectoryReadout

open Set MeasureTheory
open GeoLean.Dynamics.ForcedMultirateHistory
open GeoLean.Dynamics.FEMForcingTransfer (FollowsConstant constant_stage_laws)
open E2EAffineLikelihood (Line Mode)
open E2EJointFittedModes (affineDensity curveErrorBand affine_curve_error_sound)
open GeoLean.UQ.CalibratedPosteriorBounds (MassBound)

private def residual (map : OutputMap) (line : Line) (segment : AffineSegment) (t : ℚ) : ℚ :=
  map.at (segment.at t) - (line.intercept + t*line.slope)

private noncomputable def realResidual (map : OutputMap) (line : Line) (segment : AffineSegment)
    (t : ℝ) : ℝ :=
  map.atReal (segment.realAt t) - ((line.intercept : ℝ) + t*(line.slope : ℝ))

private theorem realResidual_cast (map : OutputMap) (line : Line) (segment : AffineSegment) (t : ℚ) :
    realResidual map line segment (t : ℝ) = (residual map line segment t : ℝ) := by
  simp only [realResidual, residual, segment.realAt_cast, map.atReal_cast,
    Rat.cast_sub, Rat.cast_add, Rat.cast_mul]

private theorem endpoints_bound (map : OutputMap) (line : Line) (segment : AffineSegment)
    {lo hi : ℚ} {t : ℝ} (within : t ∈ Icc (lo : ℝ) (hi : ℝ)) :
    |realResidual map line segment t| ≤
      ((max |residual map line segment lo| |residual map line segment hi| : ℚ) : ℝ) := by
  let radius := max |residual map line segment lo| |residual map line segment hi|
  have left : |realResidual map line segment (lo : ℝ)| ≤ (radius : ℝ) := by
    rw [realResidual_cast]
    exact_mod_cast (le_max_left |residual map line segment lo| |residual map line segment hi|)
  have right : |realResidual map line segment (hi : ℝ)| ≤ (radius : ℝ) := by
    rw [realResidual_cast]
    exact_mod_cast (le_max_right |residual map line segment lo| |residual map line segment hi|)
  by_cases collapse : (lo : ℝ) = (hi : ℝ)
  · have atLeft : t = (lo : ℝ) := le_antisymm (by simpa only [← collapse] using within.2) within.1
    rw [atLeft]
    exact left
  · have ordered : (lo : ℝ) < hi := lt_of_le_of_ne (within.1.trans within.2) collapse
    let duration : ℝ := (hi : ℝ) - lo
    let phase := (t-(lo : ℝ))/duration
    have positive : 0 < duration := sub_pos.mpr ordered
    have displacement : t-(lo : ℝ) ≤ duration := sub_le_sub_right within.2 (lo : ℝ)
    have phaseRange : 0 ≤ phase ∧ phase ≤ 1 :=
      ⟨div_nonneg (sub_nonneg.mpr within.1) positive.le,
        (div_le_iff₀ positive).mpr (by simpa only [one_mul] using displacement)⟩
    have atTime : affineAt (lo : ℝ) (hi : ℝ) phase = t := by
      have nonzero : (hi : ℝ) - lo ≠ 0 := positive.ne'
      unfold affineAt phase duration
      field_simp [nonzero]
      <;> ring
    have linear : realResidual map line segment t =
        affineAt (realResidual map line segment (lo : ℝ)) (realResidual map line segment (hi : ℝ)) phase := by
      conv_lhs => rw [← atTime]
      simp only [realResidual, OutputMap.atReal, Rate.evalReal, AffineSegment.realAt, Point.real,
        affineAt, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [linear]
    exact affine_abs_bound left right phaseRange

private def segmentRadius (map : OutputMap) (line : Line) (mode : Mode) (step : TraceStep)
    (segment : AffineSegment) : ℚ :=
  let lo := max segment.start mode.lower
  let hi := min segment.finish mode.upper
  if lo ≤ hi then
    |line.chronology| * ((|map.slowWeight| + |map.fastWeight|)*step.next.totalError +
      max |residual map line segment lo| |residual map line segment hi|)
  else 0

/-- A single certified radius for a mode, using only segments that intersect it. -/
def modeRadius (map : OutputMap) (line : Line) (mode : Mode) (trace : List TraceStep) : ℚ :=
  (trace.flatMap fun step =>
    (step.stage.segments step.previous.value).map (segmentRadius map line mode step)).foldr max 0

noncomputable def readoutDensity (map : OutputMap) (line : Line) (solution : ℝ → RealPoint)
    (t : ℝ) : ℝ :=
  (line.chronology : ℝ) * map.atReal (solution t)

private theorem foldr_max_of_mem {r : ℚ} {bounds : List ℚ} (member : r ∈ bounds) :
    r ≤ bounds.foldr max 0 := by
  induction bounds with
  | nil => simp at member
  | cons head tail ih =>
    rcases List.mem_cons.mp member with rfl | inTail
    · exact le_max_left _ _
    · exact (ih inTail).trans (le_max_right _ _)

private theorem segment_error (map : OutputMap) (line : Line) (mode : Mode)
    {step : TraceStep} {segment : AffineSegment} {solution : ℝ → RealPoint} {t : ℝ}
    (stateError : dist (segment.realAt t) (solution t) ≤ (step.next.totalError : ℝ))
    (segmentTime : t ∈ Icc (segment.start : ℝ) (segment.finish : ℝ))
    (modeTime : t ∈ Icc (mode.lower : ℝ) (mode.upper : ℝ)) :
    |readoutDensity map line solution t - affineDensity line t| ≤
      (segmentRadius map line mode step segment : ℝ) := by
  let lo := max segment.start mode.lower
  let hi := min segment.finish mode.upper
  have within : t ∈ Icc (lo : ℝ) (hi : ℝ) := by
    simp only [lo, hi, Rat.cast_max, Rat.cast_min, mem_Icc, max_le_iff, le_min_iff]
    exact ⟨⟨segmentTime.1, modeTime.1⟩, segmentTime.2, modeTime.2⟩
  have ordered : lo ≤ hi := by exact_mod_cast within.1.trans within.2
  have numerical := map.deviation stateError
  have approximation := endpoints_bound map line segment within
  have decompose : readoutDensity map line solution t - affineDensity line t =
      (line.chronology : ℝ) * ((map.atReal (solution t) - map.atReal (segment.realAt t)) +
        realResidual map line segment t) := by
    unfold readoutDensity affineDensity realResidual
    ring
  rw [decompose, abs_mul]
  have sumBound := (abs_add_le _ _).trans (add_le_add numerical approximation)
  have scaled := mul_le_mul_of_nonneg_left sumBound (abs_nonneg (line.chronology : ℝ))
  change _ ≤ ((if lo ≤ hi then
    |line.chronology| * ((|map.slowWeight| + |map.fastWeight|)*step.next.totalError +
      max |residual map line segment lo| |residual map line segment hi|) else 0 : ℚ) : ℝ)
  simpa only [if_pos ordered, Rat.cast_add, Rat.cast_mul, Rat.cast_abs] using scaled

/-- A readout enclosure over an entire checked mode, including interior ages. -/
theorem mode_readout_sound (h : History) (line : Line) (mode : Mode) (solution : ℝ → RealPoint)
    {forcing : ℝ → ℝ} {trace : List TraceStep} {last : TraceStep}
    (run : h.chain = some trace) (terminal : trace.getLast? = some last)
    (zeroForcing : h.initial.forcing = 0)
    (starts : h.initial.time ≤ mode.lower) (ends : mode.upper ≤ last.next.time)
    (ordered : mode.lower ≤ mode.upper)
    (initial : dist h.initial.value.real (solution (h.initial.time : ℝ)) ≤ (h.initial.numerical : ℝ))
    (laws : ∀ entry ∈ h.stages, FollowsStage h.model h.slowForcing entry.1 entry.2 solution forcing)
    (nonnegative : ∀ t ∈ Icc (mode.lower : ℝ) (mode.upper : ℝ), 0 ≤ readoutDensity h.maps.1 line solution t) :
    IntervalIntegrable (readoutDensity h.maps.1 line solution) volume (mode.lower : ℝ) (mode.upper : ℝ) ∧
    MassBound (curveErrorBand line mode (modeRadius h.maps.1 line mode trace))
      (∫ t in (mode.lower : ℝ)..(mode.upper : ℝ), readoutDensity h.maps.1 line solution t) := by
  have subset : Icc (mode.lower : ℝ) (mode.upper : ℝ) ⊆
      Icc (h.initial.time : ℝ) (last.next.time : ℝ) :=
    Icc_subset_Icc (by exact_mod_cast starts) (by exact_mod_cast ends)
  have continuous := (checkChain_continuous run terminal laws).mono subset
  have readoutContinuous : ContinuousOn (readoutDensity h.maps.1 line solution)
      (Icc (mode.lower : ℝ) (mode.upper : ℝ)) := by
    unfold readoutDensity OutputMap.atReal Rate.evalReal
    exact continuousOn_const.mul
      (((continuousOn_const.mul continuous.fst).add (continuousOn_const.mul continuous.snd)).add continuousOn_const)
  have realOrder : (mode.lower : ℝ) ≤ mode.upper := by exact_mod_cast ordered
  have integrable : IntervalIntegrable (readoutDensity h.maps.1 line solution) volume
      (mode.lower : ℝ) (mode.upper : ℝ) :=
    (by simpa only [uIcc_of_le realOrder] using readoutContinuous :
      ContinuousOn (readoutDensity h.maps.1 line solution) (uIcc (mode.lower : ℝ) (mode.upper : ℝ))).intervalIntegrable
  have entireInitial : dist h.initial.value.real (solution (h.initial.time : ℝ)) ≤
      (h.initial.totalError : ℝ) := by simpa only [State.totalError, zeroForcing, add_zero] using initial
  have enclosed := checkChain_encloses run laws entireInitial
  refine ⟨integrable, affine_curve_error_sound line mode _ _ ordered integrable nonnegative ?_⟩
  intro t time
  obtain ⟨step, earlier, segment, found, inside, beforeFinish⟩ :=
    checkChain_cover run terminal (subset time)
  have error := (enclosed step earlier).2 segment found t inside beforeFinish
  have listed : segmentRadius h.maps.1 line mode step segment ∈
      trace.flatMap (fun step =>
        (step.stage.segments step.previous.value).map (segmentRadius h.maps.1 line mode step)) :=
    List.mem_flatMap.mpr ⟨step, earlier, List.mem_map.mpr ⟨segment, found, rfl⟩⟩
  exact (segment_error h.maps.1 line mode error inside time).trans (by
    exact_mod_cast (foldr_max_of_mem listed))

open GeoLean.FEM
open MixedSquareProblem (problem source weak_solution_exists)

/-- The forcing law for each mode uses the same continuum output selected by
the original FEM claim and the registered trajectory. -/
theorem registered_mode_readout_sound
    {bits resultBits registrationDigest affineDigest numerical request registration affine history
      packet fem reg input result expected functional}
    (femChecked : MixedSquareReplay.Checks bits numerical request packet fem)
    (registered : GeoLean.Dynamics.RegisteredFEMReplay.Bindings bits resultBits registrationDigest affineDigest
      numerical registration affine history packet fem reg input result expected)
    (selected : packet.qoi = some functional) (line : Line) (mode : Mode) (solution : ℝ → RealPoint)
    {trace : List TraceStep} {last : TraceStep}
    (run : input.history.chain = some trace) (terminal : trace.getLast? = some last)
    (starts : input.history.initial.time ≤ mode.lower) (ends : mode.upper ≤ last.next.time)
    (ordered : mode.lower ≤ mode.upper)
    (initial : dist input.history.initial.value.real (solution (input.history.initial.time : ℝ)) ≤
      (input.history.initial.numerical : ℝ))
    (laws : ∀ entry ∈ input.history.stages, FollowsConstant input.history.model reg.slowForcing
      entry.1 solution (reg.transferReal (MixedSquareQoI.output functional
        ((problem (source packet)).value (weak_solution_exists (source packet))))))
    (nonnegative : ∀ t ∈ Icc (mode.lower : ℝ) (mode.upper : ℝ),
      0 ≤ readoutDensity input.history.maps.1 line solution t) :
    IntervalIntegrable (readoutDensity input.history.maps.1 line solution) volume
      (mode.lower : ℝ) (mode.upper : ℝ) ∧
    MassBound (curveErrorBand line mode (modeRadius input.history.maps.1 line mode trace))
      (∫ t in (mode.lower : ℝ)..(mode.upper : ℝ), readoutDensity input.history.maps.1 line solution t) := by
  have bounds : MixedSquareQoI.output functional
      ((problem (source packet)).value (weak_solution_exists (source packet))) ∈
      Icc (fem.lower : ℝ) (fem.upper : ℝ) := by
    simpa only [MixedSquareQoI.Enclosure, selected] using femChecked.enclosures.continuumOutput
  have zeroForcing := (History.check_view (OriginalHistory.replay_checked registered.replayed)).1.1
  exact mode_readout_sound input.history line mode solution run terminal zeroForcing starts ends
    ordered initial (constant_stage_laws bounds registered.endpoints laws) nonnegative

#print axioms mode_readout_sound
#print axioms registered_mode_readout_sound

end GeoLean.Statistics.E2ETrajectoryReadout

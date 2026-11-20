import GeoLean.Statistics.E2EFossilPosterior
import GeoLean.Statistics.FiniteFittedLikelihood

/-! Condition the continuous age modes on the original fitted count factors.
The coefficients and interval integrals for the readout density come from the
corresponding trajectory and readout proof. -/
namespace GeoLean.Statistics.E2EJointFittedModes

open MeasureTheory
open E2EAffineLikelihood (Line Mode)
open E2EFossilCounts (Term)
open E2EFossilPosterior (fittedHistoryBand histories originalCountProduct)
open E2EObservationReplay (Publication)
open FiniteFittedLikelihood (mulBand mul_enclosed posterior_enclosed)
open GeoLean.UQ.AffinePolygonMoments (Band)
open GeoLean.UQ.CalibratedPosteriorBounds
open GeoLean.UQ.CalibratedPosteriorMixture (probability subtractEndpoints)

abbrev Component := String × Mode

def components (terms : List Term) (modes : List Mode) : List Component :=
  (histories terms).flatMap fun history => modes.map fun mode => (history,mode)

def componentBand (publication : Publication) (terms : List Term)
    (readout : Component → Band) (component : Component) : Band :=
  mulBand (readout component) (fittedHistoryBand publication terms component.1)

noncomputable def componentMass (terms : List Term) (density : Component → ℝ → ℝ)
    (component : Component) : ℝ :=
  ∫ age in (component.2.lower : ℝ)..(component.2.upper : ℝ),
    density component age * originalCountProduct terms component.1

def normalizerBand (publication : Publication) (terms : List Term) (modes : List Mode)
    (prior : String → ℚ) (readout : Component → Band) : Band :=
  weightedBand (components terms modes) (fun c => prior c.1) (componentBand publication terms readout)

noncomputable def normalizer (terms : List Term) (modes : List Mode)
    (prior : String → ℚ) (density : Component → ℝ → ℝ) : ℝ :=
  weightedMass (components terms modes) (fun c => prior c.1) (componentMass terms density)

def historyProbabilityBand (publication : Publication) (terms : List Term) (modes : List Mode)
    (prior : String → ℚ) (readout : Component → Band) (history : String) : Band :=
  let part := weightedBand ((components terms modes).filter (fun c => c.1 == history))
    (fun c => prior c.1) (componentBand publication terms readout)
  probability part (subtractEndpoints (normalizerBand publication terms modes prior readout) part)

def componentProbabilityBand (publication : Publication) (terms : List Term) (modes : List Mode)
    (prior : String → ℚ) (readout : Component → Band) (component : Component) : Band :=
  let part := scaleBand (prior component.1) (componentBand publication terms readout component)
  probability part (subtractEndpoints (normalizerBand publication terms modes prior readout) part)

theorem component_sound (publication : Publication) (terms : List Term) (density : Component → ℝ → ℝ)
    (readout : Component → Band) (c : Component)
    (counts : MassBound (fittedHistoryBand publication terms c.1) (originalCountProduct terms c.1))
    (curve : MassBound (readout c) (∫ age in (c.2.lower : ℝ)..(c.2.upper : ℝ), density c age)) :
    MassBound (componentBand publication terms readout c) (componentMass terms density c) := by
  rw [componentMass, intervalIntegral.integral_mul_const]
  exact mul_enclosed curve counts

/-- The same continuous integral and count factor give the normalizer and both
levels of probabilities. Each history may have its own certified readout curve. -/
theorem posterior_sound (publication : Publication) (terms : List Term) (modes : List Mode)
    (prior : String → ℚ) (density : Component → ℝ → ℝ) (readout : Component → Band)
    (weights : ∀ h ∈ histories terms, 0 ≤ prior h)
    (counts : ∀ h, MassBound (fittedHistoryBand publication terms h) (originalCountProduct terms h))
    (curves : ∀ c ∈ components terms modes,
      IntervalIntegrable (density c) volume (c.2.lower : ℝ) (c.2.upper : ℝ) ∧
      MassBound (readout c) (∫ age in (c.2.lower : ℝ)..(c.2.upper : ℝ), density c age))
    (positive : 0 < (normalizerBand publication terms modes prior readout).1) :
    MassBound (normalizerBand publication terms modes prior readout) (normalizer terms modes prior density) ∧
    (∀ h, Contains (historyProbabilityBand publication terms modes prior readout h)
      (weightedMass ((components terms modes).filter (fun c => c.1 == h)) (fun c => prior c.1)
        (componentMass terms density) / normalizer terms modes prior density)) ∧
    (∀ c ∈ components terms modes,
      IntervalIntegrable (fun a => density c a * originalCountProduct terms c.1) volume
        (c.2.lower : ℝ) (c.2.upper : ℝ) ∧
      Contains (componentProbabilityBand publication terms modes prior readout c)
        ((prior c.1 : ℝ) * componentMass terms density c / normalizer terms modes prior density)) := by
  have weight_nonnegative (c : Component) (member : c ∈ components terms modes) : 0 ≤ prior c.1 := by
    obtain ⟨h, used, cell⟩ := List.mem_flatMap.mp member
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp cell
    exact weights h used
  have bounds (c : Component) (member : c ∈ components terms modes) :
      MassBound (componentBand publication terms readout c) (componentMass terms density c) :=
    component_sound publication terms density readout c (counts c.1) (curves c member).2
  have norm : MassBound (normalizerBand publication terms modes prior readout)
      (normalizer terms modes prior density) :=
    weighted_mass_enclosed _ _ _ _ weight_nonnegative bounds
  refine ⟨norm, ?_, ?_⟩
  · intro h
    exact grouped_probability_encloses _ _ _ _ _ weight_nonnegative bounds (norm.positive_of_lower positive)
  · intro c member
    exact ⟨(curves c member).1.mul_const _, posterior_enclosed weight_nonnegative bounds positive member⟩

noncomputable def affineDensity (line : Line) (x : ℝ) : ℝ :=
  (line.chronology : ℝ) * ((line.intercept : ℝ) + x * (line.slope : ℝ))

private theorem affineDensity_continuous (line : Line) : Continuous (affineDensity line) :=
  continuous_const.mul (continuous_const.add (continuous_id.mul continuous_const))

private theorem affineDensity_integral (line : Line) (mode : Mode) :
    (∫ x in (mode.lower : ℝ)..(mode.upper : ℝ), affineDensity line x) = (mode.mass line : ℝ) := by
  unfold affineDensity
  rw [intervalIntegral.integral_const_mul, ← mode.mass_integral line]

theorem affine_curve_sound (line : Line) (mode : Mode) (nonnegative : 0 ≤ mode.mass line) :
    IntervalIntegrable (affineDensity line) volume (mode.lower : ℝ) (mode.upper : ℝ) ∧
    MassBound (mode.mass line, mode.mass line)
      (∫ x in (mode.lower : ℝ)..(mode.upper : ℝ), affineDensity line x) := by
  refine ⟨(affineDensity_continuous line).intervalIntegrable _ _, ?_⟩
  rw [affineDensity_integral]
  exact ⟨nonnegative, le_rfl, le_rfl⟩

def curveErrorBand (line : Line) (mode : Mode) (radius : ℚ) : Band :=
  let widened := (mode.upper - mode.lower) * radius
  (max 0 (mode.mass line - widened), mode.mass line + widened)

/-- A certified pointwise readout error widens the exact affine integral by
the error radius times the mode length. Clip the lower endpoint at zero. -/
theorem affine_curve_error_sound (line : Line) (mode : Mode) (radius : ℚ) (density : ℝ → ℝ)
    (ordered : mode.lower ≤ mode.upper)
    (integrable : IntervalIntegrable density volume (mode.lower : ℝ) (mode.upper : ℝ))
    (nonnegative : ∀ x ∈ Set.Icc (mode.lower : ℝ) (mode.upper : ℝ), 0 ≤ density x)
    (error : ∀ x ∈ Set.Icc (mode.lower : ℝ) (mode.upper : ℝ),
      |density x - affineDensity line x| ≤ (radius : ℝ)) :
    MassBound (curveErrorBand line mode radius)
      (∫ x in (mode.lower : ℝ)..(mode.upper : ℝ), density x) := by
  have orderR : (mode.lower : ℝ) ≤ mode.upper := by exact_mod_cast ordered
  have affineIntegrable : IntervalIntegrable (affineDensity line) volume (mode.lower : ℝ) (mode.upper : ℝ) :=
    (affineDensity_continuous line).intervalIntegrable _ _
  have constant : IntervalIntegrable (fun _ => (radius : ℝ)) volume (mode.lower : ℝ) (mode.upper : ℝ) :=
    intervalIntegrable_const
  have lowerPoint x (member : x ∈ Set.Icc (mode.lower : ℝ) (mode.upper : ℝ)) :
      affineDensity line x - (radius : ℝ) ≤ density x := by
    linarith only [(abs_le.mp (error x member)).1]
  have upperPoint x (member : x ∈ Set.Icc (mode.lower : ℝ) (mode.upper : ℝ)) :
      density x ≤ affineDensity line x + (radius : ℝ) := by
    linarith only [(abs_le.mp (error x member)).2]
  have lower := intervalIntegral.integral_mono_on orderR (affineIntegrable.sub constant) integrable lowerPoint
  have upper := intervalIntegral.integral_mono_on orderR integrable (affineIntegrable.add constant) upperPoint
  rw [intervalIntegral.integral_sub affineIntegrable constant, affineDensity_integral,
    intervalIntegral.integral_const, smul_eq_mul] at lower
  rw [intervalIntegral.integral_add affineIntegrable constant, affineDensity_integral,
    intervalIntegral.integral_const, smul_eq_mul] at upper
  refine ⟨le_max_left _ _, ?_, ?_⟩
  · simpa only [curveErrorBand, Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_mul] using
      max_le (intervalIntegral.integral_nonneg orderR nonnegative) lower
  · simpa only [curveErrorBand, Rat.cast_add, Rat.cast_sub, Rat.cast_mul] using upper

#print axioms component_sound
#print axioms posterior_sound
#print axioms affine_curve_sound
#print axioms affine_curve_error_sound

end GeoLean.Statistics.E2EJointFittedModes

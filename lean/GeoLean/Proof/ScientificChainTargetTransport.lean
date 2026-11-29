import GeoLean.UQ.HistoricalUQ
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Deterministic transport of a checked forcing error through the joint affine
history. All output endpoints are exact rationals. The soundness statements
quantify over real states, forcing values, and residuals. They impose no
independence or realizability assumption on the endpoints of the output bands. -/
namespace GeoLean.Proof.ScientificChainTargetTransport

open GeoLean.UQ.HistoricalUQ (Interval History Observation)

def inside (band : Interval) (value : ℝ) : Prop :=
  (band.lower : ℝ) ≤ value ∧ value ≤ (band.upper : ℝ)

def addBands (a b : Interval) : Interval := ⟨a.lower + b.lower, a.upper + b.upper⟩

def subtractBands (a b : Interval) : Interval := ⟨a.lower - b.upper, a.upper - b.lower⟩

def affineBand (scale offset : ℚ) (band : Interval) : Interval :=
  let a := scale * band.lower + offset
  let b := scale * band.upper + offset
  ⟨min a b, max a b⟩

def expand (band : Interval) (radius : ℚ) : Interval :=
  ⟨band.lower - radius, band.upper + radius⟩

def stageForcingRadius (scale stageError : ℚ) : ℚ := |scale| * stageError

def inverseBand (history : History) (nominalInverse : Interval) (forcingRadius : ℚ) : Interval :=
  expand nominalInverse (|history.forcingGain| * forcingRadius)

def signedForcingDelta (gain nominalForcing : ℚ) (forcing : Interval) : Interval :=
  affineBand gain (-(gain * nominalForcing)) forcing

def pointPredictionBand (history : History) (nominalPrediction : Interval) (forcingRadius : ℚ) : Interval :=
  expand nominalPrediction (|history.forcingGain| * forcingRadius)

def windowPredictionBand (history : History) (nominalPrediction : Interval)
    (nominalForcing : ℚ) (forcing : Interval) : Interval :=
  addBands nominalPrediction (signedForcingDelta history.forcingGain nominalForcing forcing)

def sharedStateBand (history : History) (state : Interval) : Interval :=
  affineBand history.stateCoefficient 0 state

/-- Recover the band on `uplift + coefficient * state` by reversing the state
contribution built into the nominal inverse endpoints. -/
def fittedLatentBand (inverse stateShift : Interval) : Interval :=
  ⟨inverse.lower + stateShift.upper, inverse.upper + stateShift.lower⟩

/-- Recover the forcing and error part of the response before adding the common
latent state. The order of the state endpoints deliberately differs from a
Minkowski difference because the nominal prediction already contains them. -/
def proxyResidualBand (history : History) (prediction stateShift : Interval) : Interval :=
  ⟨prediction.lower - history.uplift - stateShift.lower,
    prediction.upper - history.uplift - stateShift.upper⟩

def intersectionBand (a b : Interval) : Option Interval :=
  let lower := max a.lower b.lower
  let upper := min a.upper b.upper
  if lower ≤ upper then some ⟨lower, upper⟩ else none

def jointLatentBand (fitted proxy observed : Interval) : Option Interval :=
  intersectionBand fitted (subtractBands observed proxy)

def jointParameterBand (fitted proxy observed stateShift : Interval) : Option Interval :=
  (jointLatentBand fitted proxy observed).map (fun latent => subtractBands latent stateShift)

def jointPredictionBand (fitted proxy : Interval) : Interval := addBands fitted proxy

theorem stageForcingRadius_sound (scale offset error : ℚ) (actual nominal : ℝ)
    (bounded : |actual - nominal| ≤ (error : ℝ)) :
    |((scale : ℝ) * actual + offset) - ((scale : ℝ) * nominal + offset)| ≤
      (stageForcingRadius scale error : ℝ) := by
  rw [show (scale : ℝ) * actual + offset - ((scale : ℝ) * nominal + offset) =
      (scale : ℝ) * (actual - nominal) by ring, abs_mul]
  simpa only [stageForcingRadius, Rat.cast_mul, Rat.cast_abs] using
    mul_le_mul_of_nonneg_left bounded (abs_nonneg (scale : ℝ))

theorem addBands_sound {a b : Interval} {x y : ℝ} (hx : inside a x) (hy : inside b y) :
    inside (addBands a b) (x + y) := by
  simpa only [inside, addBands, Rat.cast_add] using
    And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)

theorem subtractBands_sound {a b : Interval} {x y : ℝ} (hx : inside a x) (hy : inside b y) :
    inside (subtractBands a b) (x - y) := by
  simpa only [inside, subtractBands, Rat.cast_sub] using
    And.intro (sub_le_sub hx.1 hy.2) (sub_le_sub hx.2 hy.1)

theorem affineBand_sound (scale offset : ℚ) {band : Interval} {value : ℝ}
    (bound : inside band value) : inside (affineBand scale offset band) ((scale : ℝ) * value + offset) := by
  simp only [inside, affineBand, Rat.cast_min, Rat.cast_max, Rat.cast_add, Rat.cast_mul]
  by_cases h : 0 ≤ (scale : ℝ)
  · exact ⟨(min_le_left _ _).trans (add_le_add_right (mul_le_mul_of_nonneg_left bound.1 h) _),
      (add_le_add_right (mul_le_mul_of_nonneg_left bound.2 h) _).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (add_le_add_right (mul_le_mul_of_nonpos_left bound.2 (le_of_not_ge h)) _),
      (add_le_add_right (mul_le_mul_of_nonpos_left bound.1 (le_of_not_ge h)) _).trans (le_max_left _ _)⟩

theorem expand_sound {band : Interval} {nominal actual : ℝ} {radius : ℚ}
    (base : inside band nominal) (bound : |actual - nominal| ≤ (radius : ℝ)) :
    inside (expand band radius) actual := by
  obtain ⟨lo, hi⟩ := base
  obtain ⟨errLo, errHi⟩ := abs_le.mp bound
  simp only [inside, expand, Rat.cast_sub, Rat.cast_add]
  constructor <;> linarith

theorem signedForcingDelta_sound (gain nominalForcing : ℚ) {forcing : Interval} {actual : ℝ}
    (bound : inside forcing actual) :
    inside (signedForcingDelta gain nominalForcing forcing) ((gain : ℝ) * (actual - nominalForcing)) := by
  rw [show (gain : ℝ) * (actual - nominalForcing) =
    (gain : ℝ) * actual + ((-(gain * nominalForcing) : ℚ) : ℝ) by push_cast; ring]
  exact affineBand_sound gain (-(gain * nominalForcing)) bound

/-- The inverse perturbation has the opposite sign to the observation forcing. -/
theorem inverseBand_sound (history : History) {nominalInverse : Interval}
    {nominalParameter actualForcing nominalForcing : ℝ} {forcingRadius : ℚ}
    (base : inside nominalInverse nominalParameter)
    (bound : |actualForcing - nominalForcing| ≤ (forcingRadius : ℝ)) :
    inside (inverseBand history nominalInverse forcingRadius)
      (nominalParameter - (history.forcingGain : ℝ) * (actualForcing - nominalForcing)) := by
  apply expand_sound base
  rw [show nominalParameter - (history.forcingGain : ℝ) * (actualForcing - nominalForcing) - nominalParameter =
    -((history.forcingGain : ℝ) * (actualForcing - nominalForcing)) by ring, abs_neg, abs_mul]
  simpa only [Rat.cast_abs, Rat.cast_mul] using
    mul_le_mul_of_nonneg_left bound (abs_nonneg (history.forcingGain : ℝ))

theorem pointPredictionBand_sound (history : History) {nominalPrediction : Interval}
    {nominalValue actualForcing nominalForcing : ℝ} {forcingRadius : ℚ}
    (base : inside nominalPrediction nominalValue)
    (bound : |actualForcing - nominalForcing| ≤ (forcingRadius : ℝ)) :
    inside (pointPredictionBand history nominalPrediction forcingRadius)
      (nominalValue + (history.forcingGain : ℝ) * (actualForcing - nominalForcing)) := by
  apply expand_sound base
  rw [show nominalValue + (history.forcingGain : ℝ) * (actualForcing - nominalForcing) - nominalValue =
    (history.forcingGain : ℝ) * (actualForcing - nominalForcing) by ring, abs_mul]
  simpa only [Rat.cast_abs, Rat.cast_mul] using
    mul_le_mul_of_nonneg_left bound (abs_nonneg (history.forcingGain : ℝ))

theorem windowPredictionBand_sound (history : History) (nominalForcing : ℚ)
    {nominalPrediction forcing : Interval} {nominalValue actualForcing : ℝ}
    (base : inside nominalPrediction nominalValue) (bound : inside forcing actualForcing) :
    inside (windowPredictionBand history nominalPrediction nominalForcing forcing)
      (nominalValue + (history.forcingGain : ℝ) * (actualForcing - nominalForcing)) :=
  addBands_sound base (signedForcingDelta_sound history.forcingGain nominalForcing bound)

theorem sharedStateBand_sound (history : History) {state : Interval} {actual : ℝ}
    (bound : inside state actual) : inside (sharedStateBand history state) ((history.stateCoefficient : ℝ) * actual) := by
  simpa only [sharedStateBand, Rat.cast_zero, add_zero] using affineBand_sound history.stateCoefficient 0 bound

theorem intersectionBand_sound {a b : Interval} {x : ℝ} (ha : inside a x) (hb : inside b x) :
    ∃ result, intersectionBand a b = some result ∧ inside result x := by
  have hlo : (max a.lower b.lower : ℚ) ≤ min a.upper b.upper := by
    exact_mod_cast (show max (a.lower : ℝ) (b.lower : ℝ) ≤ min (a.upper : ℝ) (b.upper : ℝ) from
      (max_le ha.1 hb.1).trans (le_min ha.2 hb.2))
  refine ⟨⟨max a.lower b.lower, min a.upper b.upper⟩, by simp [intersectionBand, hlo], ?_⟩
  simpa only [inside, Rat.cast_max, Rat.cast_min] using And.intro (max_le ha.1 hb.1) (le_min ha.2 hb.2)

/-- Retain the very same latent state for the fitting and held-out readings.
An empty returned interval therefore excludes every compatible parameter. -/
theorem jointParameterBand_sound {fitted proxy observed stateShift : Interval}
    {parameter state response residual : ℝ}
    (fits : inside fitted (parameter + state)) (shift : inside stateShift state)
    (holds : inside observed response) (rest : inside proxy residual)
    (equation : response = parameter + state + residual) :
    ∃ band, jointParameterBand fitted proxy observed stateShift = some band ∧ inside band parameter := by
  have proxyLatent := subtractBands_sound holds rest
  rw [show response - residual = parameter + state by linarith] at proxyLatent
  obtain ⟨latent, equation, hc⟩ := intersectionBand_sound fits proxyLatent
  refine ⟨subtractBands latent stateShift, by simp [jointParameterBand, jointLatentBand, equation], ?_⟩
  simpa only [add_sub_cancel_right] using subtractBands_sound hc shift

theorem jointPredictionBand_sound {fitted proxy : Interval} {parameter state residual : ℝ}
    (fits : inside fitted (parameter + state)) (rest : inside proxy residual) :
    inside (jointPredictionBand fitted proxy) (parameter + state + residual) :=
  addBands_sound fits rest

private theorem intersectionBand_some {a b result : Interval} (selected : intersectionBand a b = some result) :
    result.lower ≤ result.upper ∧ ∀ value, inside result value ↔ inside a value ∧ inside b value := by
  by_cases ordered : max a.lower b.lower ≤ min a.upper b.upper
  · simp [intersectionBand, ordered] at selected
    subst result
    refine ⟨ordered, fun value => ?_⟩
    simp only [inside, Rat.cast_max, Rat.cast_min, max_le_iff, le_min_iff]
    exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩,
      fun h => ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩⟩
  · simp [intersectionBand, ordered] at selected

private theorem subtractBands_exists {a b : Interval} {x : ℝ}
    (aOrdered : a.lower ≤ a.upper) (bOrdered : b.lower ≤ b.upper)
    (inDifference : inside (subtractBands a b) x) : ∃ y, inside b y ∧ inside a (x + y) := by
  obtain ⟨lower, upper⟩ := inDifference
  simp only [subtractBands, Rat.cast_sub] at lower upper
  have ha : (a.lower : ℝ) ≤ a.upper := by exact_mod_cast aOrdered
  have hb : (b.lower : ℝ) ≤ b.upper := by exact_mod_cast bOrdered
  let y := max (b.lower : ℝ) ((a.lower : ℝ) - x)
  refine ⟨y, ⟨le_max_left _ _, max_le hb (by linarith only [lower])⟩, ?_, ?_⟩
  · have := le_max_right (b.lower : ℝ) ((a.lower : ℝ) - x)
    change (a.lower : ℝ) ≤ x + y
    linarith only [this]
  · have : y ≤ (a.upper : ℝ) - x := max_le (by linarith only [upper]) (sub_le_sub_right ha x)
    change x + y ≤ (a.upper : ℝ)
    linarith only [this]

/-- Exact projection of the relaxed interval constraints. No converse is
asserted for physical or chronology histories that generated these bounds. -/
theorem jointParameterBand_exact {fitted proxy observed stateShift result : Interval}
    (selected : jointParameterBand fitted proxy observed stateShift = some result)
    (observedOrdered : observed.lower ≤ observed.upper) (proxyOrdered : proxy.lower ≤ proxy.upper)
    (stateOrdered : stateShift.lower ≤ stateShift.upper) (parameter : ℝ) :
    inside result parameter ↔ ∃ state residual, inside stateShift state ∧ inside fitted (parameter + state) ∧
      inside proxy residual ∧ inside observed (parameter + state + residual) := by
  constructor
  · intro contained
    cases hl : jointLatentBand fitted proxy observed with
    | none => simp [jointParameterBand, hl] at selected
    | some latent =>
      simp [jointParameterBand, hl] at selected
      subst result
      have latentFacts := intersectionBand_some hl
      obtain ⟨state, stateOk, latentOk⟩ := subtractBands_exists latentFacts.1 stateOrdered contained
      obtain ⟨fittedOk, diffOk⟩ := (latentFacts.2 _).mp latentOk
      obtain ⟨residual, residualOk, responseOk⟩ := subtractBands_exists observedOrdered proxyOrdered diffOk
      exact ⟨state, residual, stateOk, fittedOk, residualOk, responseOk⟩
  · rintro ⟨state, residual, stateOk, fittedOk, residualOk, responseOk⟩
    obtain ⟨band, bandOk, contained⟩ := jointParameterBand_sound fittedOk stateOk responseOk residualOk rfl
    rw [selected] at bandOk
    cases bandOk
    exact contained

open GeoLean.UQ.HistoricalUQ (enclosure affineEnclosure inverseEnclosure predictionEnclosure)

def inverseResidualRadius (history : History) (inverse : Observation) (integrationError : ℚ) : ℚ :=
  inverse.observationError + history.forwardError + history.structuralError + integrationError

def predictionResidualRadius (history : History) (integrationError : ℚ) : ℚ :=
  history.forwardError + history.structuralError + integrationError

inductive HeldOutForcing where
  | point (radius : ℚ)
  | window (enclosure : Interval)
  deriving DecidableEq

def HeldOutForcing.contains (forcing : HeldOutForcing) (nominal : ℚ) (actual : ℝ) : Prop :=
  match forcing with
  | .point radius => |actual - nominal| ≤ (radius : ℝ)
  | .window band => inside band actual

def transportPrediction (history : History) (nominalPrediction : Interval) (nominalForcing : ℚ)
    (forcing : HeldOutForcing) : Interval :=
  match forcing with
  | .point radius => pointPredictionBand history nominalPrediction radius
  | .window band => windowPredictionBand history nominalPrediction nominalForcing band

theorem fittedLatentBand_eq (history : History) (inverse : Observation) (state : Interval)
    (integrationError radius : ℚ) :
    fittedLatentBand (inverseBand history (inverseEnclosure history inverse state integrationError) radius)
      (sharedStateBand history state) =
    enclosure (inverse.observedValue - history.forcingGain * inverse.forcing - history.preservation)
      (inverseResidualRadius history inverse integrationError + |history.forcingGain| * radius) := by
  generalize hCenter : inverse.observedValue - history.forcingGain * inverse.forcing - history.preservation = center
  dsimp [fittedLatentBand, inverseBand, inverseEnclosure, sharedStateBand, affineEnclosure, affineBand,
    expand, enclosure, inverseResidualRadius]
  rw [hCenter]
  simp only [add_zero]
  generalize hlo : history.stateCoefficient * state.lower = lo
  generalize hhi : history.stateCoefficient * state.upper = hi
  have hlo' : -history.stateCoefficient * state.lower = -lo := by rw [← hlo]; ring
  have hhi' : -history.stateCoefficient * state.upper = -hi := by rw [← hhi]; ring
  rw [hlo', hhi']
  rcases le_total lo hi with h | h
  · rw [min_eq_left h, max_eq_right h, min_eq_right (by linarith : -hi + center ≤ -lo + center),
      max_eq_left (by linarith : -hi + center ≤ -lo + center)]
    congr 1 <;> ring
  · rw [min_eq_right h, max_eq_left h, min_eq_left (by linarith : -lo + center ≤ -hi + center),
      max_eq_right (by linarith : -lo + center ≤ -hi + center)]
    congr 1 <;> ring

theorem proxyResidualBand_nominal (history : History) (heldOut : Observation) (state : Interval)
    (integrationError : ℚ) :
    proxyResidualBand history (predictionEnclosure history heldOut state integrationError)
      (sharedStateBand history state) =
    enclosure (history.forcingGain * heldOut.forcing + history.preservation)
      (predictionResidualRadius history integrationError) := by
  dsimp [proxyResidualBand, predictionEnclosure, sharedStateBand, affineEnclosure, affineBand,
    enclosure, predictionResidualRadius]
  simp only [add_zero]
  generalize history.stateCoefficient * state.lower = lo
  generalize history.stateCoefficient * state.upper = hi
  let center := history.uplift + history.forcingGain * heldOut.forcing + history.preservation
  change Interval.mk (min (lo + center) (hi + center) - _ - _ - min lo hi)
    (max (lo + center) (hi + center) + _ - _ - max lo hi) = _
  rcases le_total lo hi with h | h
  · rw [min_eq_left h, max_eq_right h, min_eq_left (add_le_add_right h center),
      max_eq_right (add_le_add_right h center)]
    dsimp [center]
    congr 1 <;> ring
  · rw [min_eq_right h, max_eq_left h, min_eq_right (add_le_add_right h center),
      max_eq_left (add_le_add_right h center)]
    dsimp [center]
    congr 1 <;> ring

theorem proxyResidualBand_transport (history : History) (nominal stateShift : Interval) (forcing : ℚ)
    (held : HeldOutForcing) :
    proxyResidualBand history (transportPrediction history nominal forcing held) stateShift =
    transportPrediction history (proxyResidualBand history nominal stateShift) forcing held := by
  cases held <;> dsimp [transportPrediction, proxyResidualBand, pointPredictionBand, expand,
    windowPredictionBand, addBands] <;> congr 1 <;> ring

/-- The enlarged fitted latent interval follows directly from the original
inverse observation and its residual budget. Merely knowing the projected
parameter and state independently would be insufficient for this conclusion. -/
theorem fittedLatentBand_sound (history : History) (inverse : Observation) (state : Interval)
    (integrationError radius : ℚ) {parameter actualState actualForcing : ℝ}
    (forcing : |actualForcing - inverse.forcing| ≤ (radius : ℝ))
    (fits : |(inverse.observedValue : ℝ) -
        (parameter + (history.stateCoefficient : ℝ) * actualState +
          (history.forcingGain : ℝ) * actualForcing + history.preservation)| ≤
      (inverseResidualRadius history inverse integrationError : ℝ)) :
    inside (fittedLatentBand (inverseBand history (inverseEnclosure history inverse state integrationError) radius)
      (sharedStateBand history state)) (parameter + (history.stateCoefficient : ℝ) * actualState) := by
  rw [fittedLatentBand_eq]
  have perturbation : |(history.forcingGain : ℝ) * (actualForcing - inverse.forcing)| ≤
      (|history.forcingGain| * radius : ℚ) := by
    rw [abs_mul, Rat.cast_mul, Rat.cast_abs]
    exact mul_le_mul_of_nonneg_left forcing (abs_nonneg (history.forcingGain : ℝ))
  obtain ⟨fitLo, fitHi⟩ := abs_le.mp fits
  obtain ⟨shiftLo, shiftHi⟩ := abs_le.mp perturbation
  simp only [inside, enclosure, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_abs] at *
  constructor <;> linarith only [fitLo, fitHi, shiftLo, shiftHi]

theorem proxyResidualBand_sound (history : History) (heldOut : Observation) (state : Interval)
    (integrationError : ℚ) (held : HeldOutForcing) {actualForcing residual : ℝ}
    (forcing : held.contains heldOut.forcing actualForcing)
    (bounded : |residual| ≤ (predictionResidualRadius history integrationError : ℝ)) :
    inside (proxyResidualBand history
      (transportPrediction history (predictionEnclosure history heldOut state integrationError) heldOut.forcing held)
      (sharedStateBand history state)) ((history.forcingGain : ℝ) * actualForcing + history.preservation + residual) := by
  rw [proxyResidualBand_transport, proxyResidualBand_nominal]
  have base : inside (enclosure (history.forcingGain * heldOut.forcing + history.preservation)
      (predictionResidualRadius history integrationError))
      ((history.forcingGain : ℝ) * (heldOut.forcing : ℝ) + history.preservation + residual) := by
    obtain ⟨lo, hi⟩ := abs_le.mp bounded
    simp only [inside, enclosure, Rat.cast_add, Rat.cast_sub, Rat.cast_mul]
    constructor <;> linarith only [lo, hi]
  rw [show (history.forcingGain : ℝ) * actualForcing + history.preservation + residual =
      ((history.forcingGain : ℝ) * (heldOut.forcing : ℝ) + history.preservation + residual) +
        (history.forcingGain : ℝ) * (actualForcing - heldOut.forcing) by ring]
  cases held with
  | point radius => exact pointPredictionBand_sound history base forcing
  | window band => exact windowPredictionBand_sound history heldOut.forcing base forcing

structure HistoricalBands where
  inverse : Interval
  predictionParameterShift : Interval
  prediction : Interval
  posteriorParameter : Option Interval
  deriving DecidableEq

def windowParameterBand (uplift : ℚ) (inverse prediction observed : Interval) : Option Interval :=
  intersectionBand inverse (addBands ⟨uplift, uplift⟩ (subtractBands observed prediction))

/-- A compatible held-out window constrains the same additive parameter. The
    nominal prediction already includes the registered uplift. -/
theorem windowParameterBand_sound {uplift : ℚ} {inverse prediction observed : Interval}
    {parameter nominal response : ℝ} (fit : inside inverse parameter)
    (predicts : inside prediction nominal) (measured : inside observed response)
    (binding : response = nominal + (parameter - uplift)) :
    ∃ band, windowParameterBand uplift inverse prediction observed = some band ∧ inside band parameter := by
  have center : inside ⟨uplift, uplift⟩ (uplift : ℝ) := ⟨le_rfl, le_rfl⟩
  have inferred := addBands_sound center (subtractBands_sound measured predicts)
  rw [show (uplift : ℝ) + (response - nominal) = parameter by linarith [binding]] at inferred
  exact intersectionBand_sound fit inferred

/-- The original v1 profile uses marginal overlap for a point observation and
    the shared additive parameter for a selected age window. -/
def transportMarginal (history : History) (inverse heldOut : Observation) (state observed : Interval)
    (inverseIntegrationError predictionIntegrationError inverseRadius : ℚ) (held : HeldOutForcing) : HistoricalBands :=
  let inverseWide := inverseBand history (inverseEnclosure history inverse state inverseIntegrationError) inverseRadius
  let nominal := transportPrediction history (predictionEnclosure history heldOut state predictionIntegrationError)
    heldOut.forcing held
  let shift := subtractBands inverseWide ⟨history.uplift, history.uplift⟩
  let prediction := addBands nominal shift
  let compatible := match held with
    | .point _ => if GeoLean.UQ.HistoricalUQ.overlaps prediction observed then some inverseWide else none
    | .window _ => windowParameterBand history.uplift inverseWide nominal observed
  ⟨inverseWide, shift, prediction, compatible⟩

/-- The joint-v2 arithmetic. The observation is the released comparison band,
which may be tighter than the original observation's nominal error band. -/
def transportJoint (history : History) (inverse heldOut : Observation) (state observed : Interval)
    (inverseIntegrationError predictionIntegrationError inverseRadius : ℚ) (held : HeldOutForcing) : HistoricalBands :=
  let inverseWide := inverseBand history (inverseEnclosure history inverse state inverseIntegrationError) inverseRadius
  let nominal := transportPrediction history (predictionEnclosure history heldOut state predictionIntegrationError)
    heldOut.forcing held
  let stateShift := sharedStateBand history state
  let fitted := fittedLatentBand inverseWide stateShift
  let proxy := proxyResidualBand history nominal stateShift
  ⟨inverseWide, subtractBands inverseWide ⟨history.uplift, history.uplift⟩,
    jointPredictionBand fitted proxy, jointParameterBand fitted proxy observed stateShift⟩

/-- A real history uses one fitted parameter and one chronology state in both
observations. Numerical forcing errors may be dependent at the two times. -/
theorem transportJoint_sound (history : History) (inverse heldOut : Observation) (state observed : Interval)
    (inverseIntegrationError predictionIntegrationError inverseRadius : ℚ) (held : HeldOutForcing)
    {parameter actualState inverseForcing heldOutForcing residual : ℝ}
    (stateOk : inside state actualState)
    (inverseForcingOk : |inverseForcing - inverse.forcing| ≤ (inverseRadius : ℝ))
    (heldOutForcingOk : held.contains heldOut.forcing heldOutForcing)
    (inverseFits : |(inverse.observedValue : ℝ) -
      (parameter + (history.stateCoefficient : ℝ) * actualState +
        (history.forcingGain : ℝ) * inverseForcing + history.preservation)| ≤
      (inverseResidualRadius history inverse inverseIntegrationError : ℝ))
    (residualOk : |residual| ≤ (predictionResidualRadius history predictionIntegrationError : ℝ))
    (observedOk : inside observed (parameter + (history.stateCoefficient : ℝ) * actualState +
      ((history.forcingGain : ℝ) * heldOutForcing + history.preservation + residual))) :
    let response := parameter + (history.stateCoefficient : ℝ) * actualState +
      ((history.forcingGain : ℝ) * heldOutForcing + history.preservation + residual)
    let result := transportJoint history inverse heldOut state observed inverseIntegrationError
      predictionIntegrationError inverseRadius held
    inside result.inverse parameter ∧ inside result.prediction response ∧
      ∃ band, result.posteriorParameter = some band ∧ inside band parameter := by
  have fitted := fittedLatentBand_sound history inverse state inverseIntegrationError inverseRadius
    inverseForcingOk inverseFits
  have shifted := sharedStateBand_sound history stateOk
  have proxy := proxyResidualBand_sound history heldOut state predictionIntegrationError held heldOutForcingOk residualOk
  refine ⟨?_, jointPredictionBand_sound fitted proxy, jointParameterBand_sound fitted shifted observedOk proxy rfl⟩
  obtain ⟨fitLo, fitHi⟩ := fitted
  obtain ⟨stateLo, stateHi⟩ := shifted
  dsimp only [transportJoint, inside, fittedLatentBand] at fitLo fitHi stateLo stateHi ⊢
  simp only [Rat.cast_add] at fitLo fitHi
  constructor <;> linarith only [fitLo, fitHi, stateLo, stateHi]

def targetUnion (scale offset : ℚ) (bands : List (Option Interval)) : List Interval :=
  bands.filterMap (fun band => band.map (affineBand scale offset))

/-- Keep the union of per-history target bands. No point in an uncovered gap
is introduced by taking a hull. -/
theorem targetUnion_sound (scale offset : ℚ) {bands : List (Option Interval)} {band : Interval}
    {parameter : ℝ} (retained : some band ∈ bands) (contained : inside band parameter) :
    ∃ component ∈ targetUnion scale offset bands, inside component ((scale : ℝ) * parameter + offset) :=
  ⟨affineBand scale offset band, List.mem_filterMap.mpr ⟨some band, retained, rfl⟩,
    affineBand_sound scale offset contained⟩

section Examples

private def decreasingHistory : History := ⟨"decreasing", 2, -2, 1, -1, 0, 0⟩
private def inverseReading : Observation := ⟨5, 0, 0, "inverse"⟩
private def heldReading : Observation := ⟨-3, 0, 3, "held-out"⟩

-- The one-sided window shifts the held-out forcing downward when gain is negative.
example : signedForcingDelta (-2) 3 ⟨4, 6⟩ = ⟨-6, -2⟩ := by decide +kernel

-- Compare the independently obtained inverse and the strictly narrower
-- parameter interval after imposing one shared state with the held-out result.
example : transportJoint decreasingHistory inverseReading heldReading ⟨1, 3⟩ ⟨-3, -3⟩ 0 0 (1/2)
      (.window ⟨4, 6⟩) = ⟨⟨4, 8⟩, ⟨2, 6⟩, ⟨-8, -2⟩, some ⟨5, 8⟩⟩ := by decide +kernel

example : (transportJoint decreasingHistory inverseReading heldReading ⟨1, 3⟩ ⟨1, 1⟩ 0 0 (1/2)
      (.window ⟨4, 6⟩)).posteriorParameter = none := by decide +kernel

end Examples

#print axioms stageForcingRadius_sound
#print axioms windowParameterBand_sound
#print axioms windowPredictionBand_sound
#print axioms jointParameterBand_sound
#print axioms jointParameterBand_exact
#print axioms transportJoint_sound
#print axioms targetUnion_sound

end GeoLean.Proof.ScientificChainTargetTransport

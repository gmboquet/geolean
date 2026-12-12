import GeoLean.Physics.GradShafranov
import GeoLean.Physics.GradShafranovTrajectory
import GeoLean.Physics.ConstrainedMagneticVariance
import GeoLean.Statistics.EfficiencyOptimization
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Source-specific bounds for OA-GEO-W2133144388

This module keeps the Hasegawa et al. (2004) reconstruction assumptions and
validation limits explicit.  It supplies no numerical fit, HT objective,
Walén slope, Cluster replay, or complete-paper claim.  In particular, the
strict regime predicate cannot be extended to a case with failed stationarity
or non-negligible inertia, including the source's regime-violating 5 July C3
reconnecting case.
-/

noncomputable section

namespace GeoLean.Geophysics.Hasegawa2004GradShafranov

open GeoLean.Statistics.ForecastEfficiency

/-- Select one of the two independently fitted transverse-pressure branches.
`true` denotes magnetosheath and `false` denotes magnetosphere. -/
def branchTransversePressure (magnetosheath : Bool)
    (sheath sphere : ℝ → ℝ) (a : ℝ) : ℝ :=
  if magnetosheath then sheath a else sphere a

/-- Abstract measured-range closure with distinct lower and upper
extrapolations.  No polynomial order, coefficient, or exponential parameter
is invented here. -/
def extendedTransversePressure (lower upper : ℝ)
    (sampled lowerExtension upperExtension : ℝ → ℝ) (a : ℝ) : ℝ :=
  if a < lower then lowerExtension a
  else if upper < a then upperExtension a else sampled a

/-- The abstract extension belongs to the exponential family up to a constant
offset.  Its parameters remain explicit inputs, not source-reported values. -/
def ExponentialExtension (extension : ℝ → ℝ) : Prop :=
  ∃ scale rate offset : ℝ, ∀ a,
    extension a = scale * Real.exp (rate * a) + offset

/-- On the sampled interval the extended closure is exactly the selected
branch fit. -/
theorem extendedTransversePressure_sampled
    (lower upper a : ℝ) (sampled lowerExtension upperExtension : ℝ → ℝ)
    (hlower : ¬a < lower) (hupper : ¬upper < a) :
    extendedTransversePressure lower upper sampled lowerExtension upperExtension a =
      sampled a := by
  simp [extendedTransversePressure, hlower, hupper]

/-- Below the measured range only the lower extrapolation is used. -/
theorem extendedTransversePressure_lower
    (lower upper a : ℝ) (sampled lowerExtension upperExtension : ℝ → ℝ)
    (ha : a < lower) :
    extendedTransversePressure lower upper sampled lowerExtension upperExtension a =
      lowerExtension a := by
  simp [extendedTransversePressure, ha]

/-- Above the measured range only the upper extrapolation is used. -/
theorem extendedTransversePressure_upper
    (lower upper a : ℝ) (sampled lowerExtension upperExtension : ℝ → ℝ)
    (hlower : ¬a < lower) (ha : upper < a) :
    extendedTransversePressure lower upper sampled lowerExtension upperExtension a =
      upperExtension a := by
  simp [extendedTransversePressure, hlower, ha]

/-- Nonvacuity of the abstract exponential-extension family. -/
theorem exponentialExtension_nonvacuity :
    ExponentialExtension (fun a => Real.exp a) := by
  refine ⟨1, 1, 0, ?_⟩
  intro a
  simp

/-- Strict quantitative regime: an invariant axis, HT-frame stationarity,
negligible inertia, and weak or absent reconnection are all premises. -/
def StrictQuantitativeRegime
    (twoDimensional stationaryHT negligibleInertia weakOrAbsentReconnection : Prop) : Prop :=
  twoDimensional ∧ stationaryHT ∧ negligibleInertia ∧ weakOrAbsentReconnection

/-- The regime predicate is inhabited; this is a logical witness, not evidence
that any particular Cluster interval satisfies it. -/
theorem strictQuantitativeRegime_nonvacuity :
    StrictQuantitativeRegime True True True True := by
  exact ⟨True.intro, True.intro, True.intro, True.intro⟩

/-- A stationarity failure bars strict quantitative application even when the
other three premises hold. -/
theorem not_strictQuantitativeRegime_of_not_stationary
    (twoDimensional stationaryHT negligibleInertia weakOrAbsentReconnection : Prop)
    (failure : ¬stationaryHT) :
    ¬StrictQuantitativeRegime twoDimensional stationaryHT
      negligibleInertia weakOrAbsentReconnection := by
  intro regime
  exact failure regime.2.1

/-- An inertia failure independently bars strict quantitative application. -/
theorem not_strictQuantitativeRegime_of_inertia
    (twoDimensional stationaryHT negligibleInertia weakOrAbsentReconnection : Prop)
    (failure : ¬negligibleInertia) :
    ¬StrictQuantitativeRegime twoDimensional stationaryHT
      negligibleInertia weakOrAbsentReconnection := by
  intro regime
  exact failure regime.2.2.1

/-- Named source guard: once the reported 5 July C3 stationarity and inertia
violations are supplied as premises, the strict theorem interface cannot be
applied to that case. -/
theorem july5C3_not_strictQuantitativeRegime
    (twoDimensional stationaryHT negligibleInertia weakOrAbsentReconnection : Prop)
    (stationarityFailure : ¬stationaryHT) (inertiaFailure : ¬negligibleInertia) :
    ¬StrictQuantitativeRegime twoDimensional stationaryHT
      negligibleInertia weakOrAbsentReconnection := by
  have violations : ¬stationaryHT ∧ ¬negligibleInertia :=
    ⟨stationarityFailure, inertiaFailure⟩
  exact not_strictQuantitativeRegime_of_not_stationary
    twoDimensional stationaryHT negligibleInertia weakOrAbsentReconnection
    violations.1

/-- Missing HT/Walén inputs are represented explicitly rather than recovered
from general MHD or least-squares algebra. -/
def HTWalenReplayReady
    (standardHTObjective slidingHTObjective rawPairedData regressionConvention
      exactIntervals : Prop) : Prop :=
  standardHTObjective ∧ slidingHTObjective ∧ rawPairedData ∧
    regressionConvention ∧ exactIntervals

/-- Numerical replay requires every undisclosed control separately. -/
def SpatialCauchyReplayReady
    (grid quadrature stencil fitParameters extrapolationParameters htWindows
      stabilityControls authorImplementation : Prop) : Prop :=
  grid ∧ quadrature ∧ stencil ∧ fitParameters ∧ extrapolationParameters ∧
    htWindows ∧ stabilityControls ∧ authorImplementation

/-- Independent holdout validation requires, at minimum, that the comparison
observations were not used for selection, raw replay occurred, and the exact
correlation convention was bound. -/
def IndependentHoldoutValidation
    (usedForSelection rawClusterReplay correlationConventionBound : Prop) : Prop :=
  ¬usedForSelection ∧ rawClusterReplay ∧ correlationConventionBound

/-- Selection use is incompatible with the declared untouched-holdout scope. -/
theorem not_independentHoldout_of_selection
    (usedForSelection rawClusterReplay correlationConventionBound : Prop)
    (selected : usedForSelection) :
    ¬IndependentHoldoutValidation usedForSelection rawClusterReplay
      correlationConventionBound := by
  intro holdout
  exact holdout.1 selected

/-- Conditional finite-Pearson bound for a source coefficient only after its
coefficient is identified with the module's uniform centered convention on
the exact paired index set. -/
theorem sourceCorrelation_abs_le_one {Index : Type*} [Fintype Index] [Nonempty Index]
    (predicted measured : Index → ℝ) (cc : ℝ)
    (predictedVariance : 0 < variance predicted)
    (measuredVariance : 0 < variance measured)
    (convention : cc = pearson predicted measured) :
    |cc| ≤ 1 := by
  rw [convention]
  exact GeoLean.Statistics.EfficiencyOptimization.pearson_abs_le_one
    predicted measured predictedVariance measuredVariance

/-- Two distinct finite samples make the conditional Pearson theorem
nonvacuous.  This does not recompute any published correlation coefficient. -/
theorem sourceCorrelation_nonvacuity :
    |pearson (![0, 1] : Fin 2 → ℝ) (![0, 1] : Fin 2 → ℝ)| ≤ 1 := by
  apply sourceCorrelation_abs_le_one _ _ _ _ _ rfl <;>
    norm_num [variance, mean, Fintype.expect_eq_sum_div_card, Fin.sum_univ_succ]

end GeoLean.Geophysics.Hasegawa2004GradShafranov

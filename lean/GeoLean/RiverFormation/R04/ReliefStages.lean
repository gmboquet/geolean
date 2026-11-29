import GeoLean.RiverFormation.R04.IntegralContraction
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Positivity

/-! Physical-time and acquired affine relief on one original forcing segment. -/
namespace GeoLean.RiverFormation.R04.ReliefStages

open MeasureTheory Set IntegralContraction

structure Band where
  nominal : ℚ
  lower : ℚ
  upper : ℚ
  coveredLower : lower ≤ nominal
  coveredUpper : nominal ≤ upper

def Band.radius (band : Band) : ℚ := max (band.nominal - band.lower) (band.upper - band.nominal)

def Band.Contains (band : Band) (actual : ℝ) : Prop := (band.lower : ℝ) ≤ actual ∧ actual ≤ (band.upper : ℝ)

theorem Band.radius_nonnegative (band : Band) : 0 ≤ band.radius :=
  (sub_nonneg.mpr band.coveredLower).trans (le_max_left _ _)

theorem Band.radius_sound (band : Band) {actual : ℝ} (inside : band.Contains actual) :
    |actual - (band.nominal : ℝ)| ≤ (band.radius : ℝ) := by
  unfold Band.radius
  simp only [Rat.cast_max, Rat.cast_sub]
  apply abs_le.mpr
  constructor
  · have lower := le_max_left ((band.nominal : ℝ) - (band.lower : ℝ)) ((band.upper : ℝ) - (band.nominal : ℝ))
    linarith [inside.1]
  · exact (sub_le_sub_right inside.2 _).trans (le_max_right _ _)

structure Action where
  id : String
  atTime : ℚ
  jump : Band

structure Stage where
  left : ℚ
  right : ℚ
  ordered : left < right
  factor : ℚ
  accelerated : 1 ≤ factor
  morphologyDuration : ℚ
  morphologyExact : morphologyDuration = factor * (right - left)
  opening : ℚ
  preAction : ℚ
  closing : ℚ
  uplift : Band
  baseLevel : Band
  incision : Band
  physicalIncision : 0 ≤ incision.lower
  solverTolerance : ℚ
  action : Option Action
  actionTime : ∀ event ∈ action, event.atTime = right
  actionExact : closing = preAction + ((action.map (·.jump.nominal)).getD 0)

def Stage.duration (stage : Stage) : ℚ := stage.right - stage.left

theorem Stage.duration_pos (stage : Stage) : 0 < stage.duration := sub_pos.mpr stage.ordered

def Stage.slope (stage : Stage) : ℚ := (stage.preAction - stage.opening) / stage.duration

def Stage.acceleratedDrift (stage : Stage) : ℚ :=
  stage.uplift.nominal - stage.baseLevel.nominal - stage.factor * stage.incision.nominal * max 0 stage.opening

def Stage.predicted (stage : Stage) : ℚ := stage.opening + stage.duration * stage.acceleratedDrift

def Stage.interpolant (stage : Stage) (time : ℝ) : ℝ :=
  (stage.opening : ℝ) + (stage.slope : ℝ) * (time - (stage.left : ℝ))

theorem Stage.interpolant_left (stage : Stage) : stage.interpolant stage.left = stage.opening := by
  simp [Stage.interpolant]

theorem Stage.interpolant_right (stage : Stage) : stage.interpolant stage.right = stage.preAction := by
  have duration : (stage.duration : ℝ) ≠ 0 := by exact_mod_cast stage.duration_pos.ne'
  have elapsed : (stage.duration : ℝ) = (stage.right : ℝ) - (stage.left : ℝ) := Rat.cast_sub _ _
  unfold Stage.interpolant Stage.slope
  rw [Rat.cast_div, Rat.cast_sub]
  rw [← elapsed, div_mul_cancel₀ _ duration]
  ring

def drift (uplift baseLevel incision relief : ℝ) : ℝ := uplift - baseLevel - incision * max 0 relief

theorem drift_antitone {uplift baseLevel incision : ℝ} (nonnegative : 0 ≤ incision) :
    Antitone (drift uplift baseLevel incision) := by
  intro lower upper ordered
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (max_le_max le_rfl ordered) nonnegative) _

structure Channels where
  solver : ℚ
  timeStep : ℚ
  acceleration : ℚ
  uplift : ℚ
  baseLevel : ℚ
  climate : ℚ
  deriving DecidableEq, Repr

def Channels.total (channels : Channels) : ℚ :=
  channels.solver + channels.timeStep + channels.acceleration + channels.uplift + channels.baseLevel + channels.climate

def Channels.scale (channels : Channels) (duration : ℚ) : Channels :=
  ⟨duration * channels.solver, duration * channels.timeStep, duration * channels.acceleration,
   duration * channels.uplift, duration * channels.baseLevel, duration * channels.climate⟩

theorem Channels.total_scale (channels : Channels) (duration : ℚ) :
    (channels.scale duration).total = duration * channels.total := by
  simp only [Channels.total, Channels.scale]
  ring

def Stage.rates (stage : Stage) : Channels :=
  let incision := stage.incision.nominal
  let opening := max 0 stage.opening
  let final := max 0 stage.preAction
  ⟨|stage.slope - stage.acceleratedDrift|, incision * |final - opening|,
    (stage.factor - 1) * incision * opening, stage.uplift.radius, stage.baseLevel.radius,
    stage.incision.radius * max opening final⟩

def Stage.increments (stage : Stage) : Channels := stage.rates.scale stage.duration

theorem Stage.solver_error (stage : Stage) : stage.increments.solver = |stage.preAction - stage.predicted| := by
  have duration := stage.duration_pos
  unfold Stage.increments Channels.scale Stage.rates Stage.slope Stage.predicted
  change stage.duration * |(stage.preAction - stage.opening) / stage.duration - stage.acceleratedDrift| = _
  rw [← abs_of_nonneg duration.le, ← abs_mul]
  congr 1
  rw [abs_of_nonneg duration.le, mul_sub, mul_comm stage.duration (_ / _), div_mul_cancel₀ _ duration.ne']
  ring

private theorem Stage.rate_nonnegative (stage : Stage) : 0 ≤ stage.rates.total := by
  have incision : 0 ≤ stage.incision.nominal := stage.physicalIncision.trans stage.incision.coveredLower
  have acceleration := sub_nonneg.mpr stage.accelerated
  have uplift := stage.uplift.radius_nonnegative
  have base := stage.baseLevel.radius_nonnegative
  have climate := stage.incision.radius_nonnegative
  unfold Stage.rates Channels.total
  positivity

private theorem Stage.erosion_bounds (stage : Stage) {time : ℝ}
    (inside : time ∈ Icc (stage.left : ℝ) (stage.right : ℝ)) :
    |max 0 (stage.interpolant time) - max 0 (stage.opening : ℝ)| ≤ |max 0 (stage.preAction : ℝ) - max 0 (stage.opening : ℝ)| ∧
      max 0 (stage.interpolant time) ≤ max (max 0 (stage.opening : ℝ)) (max 0 (stage.preAction : ℝ)) := by
  by_cases nonnegative : (0 : ℝ) ≤ (stage.slope : ℝ)
  · have monotone : Monotone stage.interpolant := fun _ _ ordered =>
      add_le_add_left (mul_le_mul_of_nonneg_left (sub_le_sub_right ordered _) nonnegative) _
    have earlier := monotone inside.1
    have later := monotone inside.2
    rw [stage.interpolant_left] at earlier
    rw [stage.interpolant_right] at later
    have start := max_le_max_left 0 earlier
    have finish := max_le_max_left 0 later
    rw [abs_of_nonneg (sub_nonneg.mpr start), abs_of_nonneg (sub_nonneg.mpr (start.trans finish))]
    exact ⟨sub_le_sub_right finish _, finish.trans (le_max_right _ _)⟩
  · have antitone : Antitone stage.interpolant := fun _ _ ordered =>
      add_le_add_left (mul_le_mul_of_nonpos_left (sub_le_sub_right ordered _) (le_of_not_ge nonnegative)) _
    have earlier := antitone inside.1
    have later := antitone inside.2
    rw [stage.interpolant_left] at earlier
    rw [stage.interpolant_right] at later
    have start := max_le_max_left 0 earlier
    have finish := max_le_max_left 0 later
    rw [abs_of_nonpos (sub_nonpos.mpr start), abs_of_nonpos (sub_nonpos.mpr (finish.trans start))]
    exact ⟨neg_le_neg (sub_le_sub_right finish _), start.trans (le_max_left _ _)⟩

/-- Separate the finite solver, time-step, acceleration, and forcing contributions. -/
theorem Stage.drift_defect (stage : Stage) {time uplift baseLevel incision : ℝ}
    (inside : time ∈ Icc (stage.left : ℝ) (stage.right : ℝ))
    (actualUplift : stage.uplift.Contains uplift) (actualBase : stage.baseLevel.Contains baseLevel)
    (actualIncision : stage.incision.Contains incision) :
    |(stage.slope : ℝ) - drift uplift baseLevel incision (stage.interpolant time)| ≤ (stage.rates.total : ℝ) := by
  let nominalU : ℝ := stage.uplift.nominal
  let nominalB : ℝ := stage.baseLevel.nominal
  let nominalK : ℝ := stage.incision.nominal
  let opening : ℝ := max 0 (stage.opening : ℝ)
  let erosion := max 0 (stage.interpolant time)
  let solver : ℝ := (stage.slope : ℝ) - (stage.acceleratedDrift : ℝ)
  let acceleration : ℝ := ((stage.factor : ℝ) - 1) * nominalK * opening
  let discretization : ℝ := nominalK * (erosion - opening)
  let climate : ℝ := (incision - nominalK) * erosion
  have nonnegativeK : 0 ≤ nominalK := by
    change (0 : ℝ) ≤ (stage.incision.nominal : ℝ)
    exact_mod_cast stage.physicalIncision.trans stage.incision.coveredLower
  have factor : (1 : ℝ) ≤ (stage.factor : ℝ) := by exact_mod_cast stage.accelerated
  have nonnegativeAcceleration : 0 ≤ acceleration :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr factor) nonnegativeK) (le_max_left _ _)
  have separation : (stage.slope : ℝ) - drift uplift baseLevel incision (stage.interpolant time) =
      solver + discretization + (-acceleration) + (nominalU - uplift) + (baseLevel - nominalB) + climate := by
    simp only [solver, discretization, acceleration, nominalU, nominalB, nominalK, climate, opening, erosion, drift,
      Stage.acceleratedDrift, Rat.cast_sub, Rat.cast_mul, Rat.cast_max, Rat.cast_zero]
    ring
  have triangle₁ := abs_add_le solver discretization
  have triangle₂ := abs_add_le (solver + discretization) (-acceleration)
  have triangle₃ := abs_add_le (solver + discretization + (-acceleration)) (nominalU - uplift)
  have triangle₄ := abs_add_le (solver + discretization + (-acceleration) + (nominalU - uplift)) (baseLevel - nominalB)
  have triangle₅ := abs_add_le (solver + discretization + (-acceleration) + (nominalU - uplift) + (baseLevel - nominalB)) climate
  have timeVariation := stage.erosion_bounds inside
  have step : |discretization| ≤ nominalK * |max 0 (stage.preAction : ℝ) - opening| := by
    rw [abs_mul, abs_of_nonneg nonnegativeK]
    exact mul_le_mul_of_nonneg_left timeVariation.1 nonnegativeK
  have load : |nominalU - uplift| ≤ (stage.uplift.radius : ℝ) := by
    rw [abs_sub_comm]
    exact stage.uplift.radius_sound actualUplift
  have base : |baseLevel - nominalB| ≤ (stage.baseLevel.radius : ℝ) := stage.baseLevel.radius_sound actualBase
  have climateBound : |climate| ≤ (stage.incision.radius : ℝ) * max opening (max 0 (stage.preAction : ℝ)) := by
    rw [abs_mul, abs_of_nonneg (le_max_left _ _ : 0 ≤ erosion)]
    have radius : (0 : ℝ) ≤ (stage.incision.radius : ℝ) := by exact_mod_cast stage.incision.radius_nonnegative
    exact mul_le_mul (stage.incision.radius_sound actualIncision) timeVariation.2 (le_max_left _ _) radius
  rw [separation]
  simp only [Channels.total, Stage.rates, Rat.cast_add, Rat.cast_sub, Rat.cast_abs, Rat.cast_mul, Rat.cast_max, Rat.cast_zero, Rat.cast_one]
  change |solver + discretization + (-acceleration) + (nominalU - uplift) + (baseLevel - nominalB) + climate| ≤
    |solver| + nominalK * |max 0 (stage.preAction : ℝ) - opening| + acceleration +
      (stage.uplift.radius : ℝ) + (stage.baseLevel.radius : ℝ) + (stage.incision.radius : ℝ) * max opening (max 0 (stage.preAction : ℝ))
  rw [abs_neg, abs_of_nonneg nonnegativeAcceleration] at triangle₂
  linarith only [triangle₁, triangle₂, triangle₃, triangle₄, triangle₅, step, load, base, climateBound]

structure Realization (stage : Stage) (physical uplift baseLevel incision : ℝ → ℝ) : Prop where
  trace : Trace (fun time => drift (uplift time) (baseLevel time) (incision time) (physical time))
    physical (stage.left : ℝ) (stage.right : ℝ)
  drivers : ∀ᵐ time ∂volume.restrict (Ioo (stage.left : ℝ) (stage.right : ℝ)),
    stage.uplift.Contains (uplift time) ∧ stage.baseLevel.Contains (baseLevel time) ∧ stage.incision.Contains (incision time)

theorem Stage.pre_action_bound (stage : Stage) {physical uplift baseLevel incision : ℝ → ℝ}
    (realized : Realization stage physical uplift baseLevel incision) :
    |physical stage.right - (stage.preAction : ℝ)| ≤ |physical stage.left - (stage.opening : ℝ)| + (stage.increments.total : ℝ) := by
  have trace := realized.trace.sub_affine stage.opening stage.slope
  have nonnegative : (0 : ℝ) ≤ (stage.rates.total : ℝ) := by exact_mod_cast stage.rate_nonnegative
  have floor : (0 : ℝ) ≤ (stage.incision.lower : ℝ) := by exact_mod_cast stage.physicalIncision
  have interior : ∀ᵐ time ∂volume.restrict (Ioo (stage.left : ℝ) (stage.right : ℝ)),
      time ∈ Ioo (stage.left : ℝ) (stage.right : ℝ) := ae_restrict_mem measurableSet_Ioo
  have enclosing := trace.abs_growth nonnegative (by
    filter_upwards [realized.drivers, interior] with time bands member sign
    have ordering : stage.interpolant time ≤ physical time := sub_nonneg.mp sign
    have comparison := drift_antitone (uplift := uplift time) (baseLevel := baseLevel time) (floor.trans bands.2.2.1) ordering
    have localLower := (abs_le.mp (stage.drift_defect ⟨member.1.le, member.2.le⟩ bands.1 bands.2.1 bands.2.2)).1
    linarith) (by
    filter_upwards [realized.drivers, interior] with time bands member sign
    have ordering : physical time ≤ stage.interpolant time := sub_nonpos.mp sign
    have comparison := drift_antitone (uplift := uplift time) (baseLevel := baseLevel time) (floor.trans bands.2.2.1) ordering
    have localUpper := (abs_le.mp (stage.drift_defect ⟨member.1.le, member.2.le⟩ bands.1 bands.2.1 bands.2.2)).2
    linarith)
  change |physical stage.right - stage.interpolant stage.right| ≤ |physical stage.left - stage.interpolant stage.left| + _ at enclosing
  rw [stage.interpolant_right, stage.interpolant_left] at enclosing
  rw [Stage.increments, Channels.total_scale, Rat.cast_mul, mul_comm (stage.duration : ℝ), Stage.duration, Rat.cast_sub]
  exact enclosing

def Stage.jumpNominal (stage : Stage) : ℚ := (stage.action.map (·.jump.nominal)).getD 0
def Stage.jumpRadius (stage : Stage) : ℚ := (stage.action.map (·.jump.radius)).getD 0

def Stage.JumpRealization (stage : Stage) (jump : ℝ) : Prop :=
  match stage.action with
  | none => jump = 0
  | some event => event.jump.Contains jump

theorem Stage.closing_bound (stage : Stage) {physicalPre jump radius : ℝ}
    (pre : |physicalPre - (stage.preAction : ℝ)| ≤ radius) (realized : stage.JumpRealization jump) :
    |physicalPre + jump - (stage.closing : ℝ)| ≤ radius + (stage.jumpRadius : ℝ) := by
  have action : stage.closing = stage.preAction + stage.jumpNominal := stage.actionExact
  have bound : |jump - (stage.jumpNominal : ℝ)| ≤ (stage.jumpRadius : ℝ) := by
    cases event : stage.action with
    | none =>
      have zero : jump = 0 := by simpa only [Stage.JumpRealization, event] using realized
      simp [Stage.jumpNominal, Stage.jumpRadius, event, zero]
    | some details =>
      have within : details.jump.Contains jump := by simpa only [Stage.JumpRealization, event] using realized
      simpa [Stage.jumpNominal, Stage.jumpRadius, event] using details.jump.radius_sound within
  rw [action, Rat.cast_add]
  have same : physicalPre + jump - ((stage.preAction : ℝ) + (stage.jumpNominal : ℝ)) =
      (physicalPre - (stage.preAction : ℝ)) + (jump - (stage.jumpNominal : ℝ)) := by ring
  rw [same]
  exact (abs_add_le _ _).trans (add_le_add pre bound)

end GeoLean.RiverFormation.R04.ReliefStages

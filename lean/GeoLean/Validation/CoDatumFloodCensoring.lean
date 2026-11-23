import GeoLean.Validation.CoDatumFloodObservation

/-! Missing and censored elevation readings provide only their original
endpoints. The nonnegative physical depth gives a universal lower bound,
and an upper endpoint requires both relevant elevation endpoints. -/
namespace GeoLean.Validation.CoDatumFloodObservation

open SharedSystematicConsistency (Band realBand)

inductive Elevation where
  | missing
  | bounded (reported : Band)
  | atLeast (lower : ℚ)
  | atMost (upper : ℚ)
  deriving DecidableEq

def Elevation.lower : Elevation → Option ℚ
  | .missing | .atMost _ => none
  | .bounded band => some band.1
  | .atLeast lower => some lower

def Elevation.upper : Elevation → Option ℚ
  | .missing | .atLeast _ => none
  | .bounded band => some band.2
  | .atMost upper => some upper

def LowerBound (bound : Option ℚ) (actual : ℝ) : Prop :=
  ∀ endpoint, bound = some endpoint → (endpoint : ℝ) ≤ actual

def UpperBound (bound : Option ℚ) (actual : ℝ) : Prop :=
  ∀ endpoint, bound = some endpoint → actual ≤ (endpoint : ℝ)

def Elevation.Contains (elevation : Elevation) (actual : ℝ) : Prop :=
  LowerBound elevation.lower actual ∧ UpperBound elevation.upper actual

structure DepthRange where
  lower : ℚ
  upper : Option ℚ
  deriving DecidableEq

def DepthRange.Contains (range : DepthRange) (actual : ℝ) : Prop :=
  (range.lower : ℝ) ≤ actual ∧ UpperBound range.upper actual

structure PartialEnclosure where
  readings : Pair Elevation
  contrastResidual : Band
  deriving DecidableEq

private def diff (left right : Option ℚ) (error : ℚ) : Option ℚ :=
  match left, right with
  | some first, some second => some (first - second - error)
  | _, _ => none

private theorem diff_lower {water bed : Option ℚ} {err : ℚ} {w b e : ℝ}
    (waterLower : LowerBound water w) (bedUpper : UpperBound bed b) (residualUpper : e ≤ (err : ℝ)) :
    LowerBound (diff water bed err) (w - b - e) := by
  intro endpoint present
  cases water with
  | none => simp [diff] at present
  | some water =>
    cases bed with
    | none => simp [diff] at present
    | some bed =>
      simp only [diff, Option.some.injEq] at present
      subst endpoint
      simpa only [Rat.cast_sub] using
        sub_le_sub (sub_le_sub (waterLower water rfl) (bedUpper bed rfl)) residualUpper

private theorem diff_upper {water bed : Option ℚ} {err : ℚ} {w b e : ℝ}
    (waterUpper : UpperBound water w) (bedLower : LowerBound bed b) (residualLower : (err : ℝ) ≤ e) :
    UpperBound (diff water bed err) (w - b - e) := by
  intro endpoint present
  cases water with
  | none => simp [diff] at present
  | some water =>
    cases bed with
    | none => simp [diff] at present
    | some bed =>
      simp only [diff, Option.some.injEq] at present
      subst endpoint
      simpa only [Rat.cast_sub] using
        sub_le_sub (sub_le_sub (waterUpper water rfl) (bedLower bed rfl)) residualLower

private def PartialEnclosure.lower (accepted : PartialEnclosure) : Option ℚ :=
  diff accepted.readings.water.lower accepted.readings.bed.upper accepted.contrastResidual.2

private def PartialEnclosure.upper (accepted : PartialEnclosure) : Option ℚ :=
  diff accepted.readings.water.upper accepted.readings.bed.lower accepted.contrastResidual.1

def PartialEnclosure.depth (accepted : PartialEnclosure) : DepthRange :=
  ⟨max 0 (accepted.lower.getD 0), accepted.upper.map (max 0)⟩

theorem PartialEnclosure.depth_sound (accepted : PartialEnclosure)
    {observed truth residual : Pair ℝ} {offset : ℝ} (joint : CoDatum observed truth residual offset)
    (water : accepted.readings.water.Contains observed.water)
    (bed : accepted.readings.bed.Contains observed.bed)
    (contrast : residual.contrast ∈ realBand accepted.contrastResidual) :
    accepted.depth.Contains (physicalDepth truth) := by
  have lower : LowerBound accepted.lower truth.contrast := by
    rw [joint.contrast_eq]
    exact diff_lower water.1 bed.2 contrast.2
  have upper : UpperBound accepted.upper truth.contrast := by
    rw [joint.contrast_eq]
    exact diff_upper water.2 bed.1 contrast.1
  constructor
  · simp only [PartialEnclosure.depth, Rat.cast_max, Rat.cast_zero, physicalDepth]
    cases exact : accepted.lower with
    | none => simp
    | some endpoint => exact max_le_max le_rfl (lower endpoint exact)
  · intro endpoint bound
    change accepted.upper.map (max 0) = some endpoint at bound
    cases exact : accepted.upper with
    | none => simp [exact] at bound
    | some last =>
      simp only [exact, Option.map_some, Option.some.injEq] at bound
      subst endpoint
      simpa only [Rat.cast_max, Rat.cast_zero, physicalDepth] using max_le_max le_rfl (upper last exact)

theorem PartialEnclosure.missing_water (accepted : PartialEnclosure)
    (missing : accepted.readings.water = .missing) : accepted.depth = ⟨0, none⟩ := by
  simp [PartialEnclosure.depth, PartialEnclosure.lower, PartialEnclosure.upper, missing, Elevation.lower,
    Elevation.upper, diff]

#print axioms PartialEnclosure.depth_sound
#print axioms PartialEnclosure.missing_water

end GeoLean.Validation.CoDatumFloodObservation

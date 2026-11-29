import GeoLean.Dynamics.AffineMultirateTwoStepSource

/-! Exact point and closed-window forcing projections of the checked rational
affine multirate trajectory. A physical trajectory's state error remains an
explicit premise of the enclosure theorem. -/
namespace GeoLean.Dynamics.AffineForcingWindow

open GeoLean.Wire (Limits)

structure Interval where
  lower : ℚ
  upper : ℚ
  deriving DecidableEq, Repr

def Interval.contains (box : Interval) (value : ℚ) : Prop :=
  box.lower ≤ value ∧ value ≤ box.upper

def Interval.affine (box : Interval) (scale offset : ℚ) : Interval :=
  let left := scale * box.lower + offset
  let right := scale * box.upper + offset
  ⟨min left right, max left right⟩

def Interval.expand (box : Interval) (radius : ℚ) : Interval :=
  ⟨box.lower - radius, box.upper + radius⟩

def Interval.intersection (box other : Interval) : Interval :=
  ⟨max box.lower other.lower, min box.upper other.upper⟩

def Interval.hull (box other : Interval) : Interval :=
  ⟨min box.lower other.lower, max box.upper other.upper⟩

def Interval.distanceUpper (box : Interval) (center : ℚ) : ℚ :=
  max |box.lower - center| |box.upper - center|

theorem Interval.distanceUpper_bounds {box : Interval} {value center : ℚ} (inside : box.contains value) :
    |value - center| ≤ box.distanceUpper center := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · calc
      -box.distanceUpper center ≤ -|box.lower - center| := neg_le_neg (le_max_left _ _)
      _ ≤ box.lower - center := neg_abs_le _
      _ ≤ value - center := sub_le_sub_right inside.1 _
  · calc
      value - center ≤ box.upper - center := sub_le_sub_right inside.2 _
      _ ≤ |box.upper - center| := le_abs_self _
      _ ≤ box.distanceUpper center := le_max_right _ _

theorem Interval.affine_contains {box : Interval} {nominal scale offset : ℚ}
    (inBox : box.contains nominal) : (box.affine scale offset).contains (scale * nominal + offset) := by
  rcases inBox with ⟨lower, upper⟩
  by_cases nonnegative : 0 ≤ scale
  · exact ⟨(min_le_left _ _).trans (add_le_add_right (mul_le_mul_of_nonneg_left lower nonnegative) _),
      (add_le_add_right (mul_le_mul_of_nonneg_left upper nonnegative) _).trans (le_max_right _ _)⟩
  · have nonpositive : scale ≤ 0 := le_of_lt (lt_of_not_ge nonnegative)
    exact ⟨(min_le_right _ _).trans (add_le_add_right (mul_le_mul_of_nonpos_left upper nonpositive) _),
      (add_le_add_right (mul_le_mul_of_nonpos_left lower nonpositive) _).trans (le_max_left _ _)⟩

theorem Interval.expand_contains {box : Interval} {nominal actual radius : ℚ}
    (inBox : box.contains nominal) (error : |actual - nominal| ≤ radius) :
    (box.expand radius).contains actual := by
  rcases inBox with ⟨lower, upper⟩
  rcases abs_le.mp error with ⟨down, up⟩
  exact ⟨by dsimp [Interval.expand]; linarith, by dsimp [Interval.expand]; linarith⟩

theorem Interval.affine_expand_contains {box : Interval} {nominal actual radius scale offset : ℚ}
    (inBox : box.contains nominal) (error : |actual - nominal| ≤ radius) :
    ((box.affine scale offset).expand (|scale| * radius)).contains (scale * actual + offset) := by
  apply expand_contains (affine_contains inBox)
  rw [show scale * actual + offset - (scale * nominal + offset) = scale * (actual - nominal) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_left error (abs_nonneg _)

theorem Interval.hull_contains_left {box other : Interval} {value : ℚ} (inside : box.contains value) :
    (box.hull other).contains value :=
  ⟨(min_le_left _ _).trans inside.1, inside.2.trans (le_max_left _ _)⟩

theorem Interval.hull_contains_right {box other : Interval} {value : ℚ} (inside : other.contains value) :
    (box.hull other).contains value :=
  ⟨(min_le_right _ _).trans inside.1, inside.2.trans (le_max_right _ _)⟩

private def hull? : List Interval → Option Interval
  | [] => none
  | head :: rest => some (rest.foldl Interval.hull head)

private theorem hullFoldContains {head row : Interval} {rest : List Interval} {value : ℚ}
    (member : row ∈ head :: rest) (inside : row.contains value) :
    (rest.foldl Interval.hull head).contains value := by
  induction rest generalizing head row with
  | nil => simpa using (List.mem_singleton.mp member ▸ inside)
  | cons next remaining ih =>
    rcases List.mem_cons.mp member with eq | tail
    · subst row
      exact ih (head := head.hull next) List.mem_cons_self (Interval.hull_contains_left inside)
    · rcases List.mem_cons.mp tail with eq | later
      · subst row
        exact ih (head := head.hull next) List.mem_cons_self (Interval.hull_contains_right inside)
      · exact ih (head := head.hull next) (List.mem_cons_of_mem _ later) inside

private theorem hullContains {rows : List Interval} {hull row : Interval} {value : ℚ}
    (built : hull? rows = some hull) (member : row ∈ rows) (inside : row.contains value) : hull.contains value := by
  cases rows with
  | nil => simp at member
  | cons head rest =>
    have exactHull : rest.foldl Interval.hull head = hull := Option.some.inj built
    rw [← exactHull]
    exact hullFoldContains member inside

structure Segment where
  time : Interval
  initial : ℚ
  terminal : ℚ
  deriving DecidableEq, Repr

def Segment.slope (piece : Segment) : ℚ :=
  (piece.terminal - piece.initial) / (piece.time.upper - piece.time.lower)

def Segment.intercept (piece : Segment) : ℚ := piece.initial - piece.slope * piece.time.lower

def Segment.at (piece : Segment) (time : ℚ) : ℚ := piece.slope * time + piece.intercept

/-- The image of the clipped affine segment is exactly the interval spanned by
    its clipped endpoint values. Both adjacent micro-intervals agree at a knot. -/
def Segment.nominalOn? (piece : Segment) (clip : Interval) : Option Interval :=
  let intersection := piece.time.intersection clip
  if intersection.lower ≤ intersection.upper then some (intersection.affine piece.slope piece.intercept)
  else none

theorem Segment.nominalOn_contains {piece : Segment} {clip enclosing : Interval} {time : ℚ}
    (projected : piece.nominalOn? clip = some enclosing)
    (inSegment : piece.time.contains time) (inClip : clip.contains time) : enclosing.contains (piece.at time) := by
  have within : (piece.time.intersection clip).contains time :=
    ⟨max_le inSegment.1 inClip.1, le_min inSegment.2 inClip.2⟩
  have ordered := within.1.trans within.2
  have eq : (piece.time.intersection clip).affine piece.slope piece.intercept = enclosing :=
    Option.some.inj (by simpa only [Segment.nominalOn?, if_pos ordered] using projected)
  rw [← eq]
  exact Interval.affine_contains within

structure Stage where
  time : Interval
  states : List ℚ
  stateErrorUpper : ℚ
  deriving DecidableEq, Repr

def Stage.step (stage : Stage) : ℚ :=
  (stage.time.upper - stage.time.lower) / ((stage.states.length - 1 : Nat) : ℚ)

def Stage.knot (stage : Stage) (index : Nat) : ℚ := stage.time.lower + (index : ℚ) * stage.step

def Stage.segments (stage : Stage) : List Segment :=
  (stage.states.zip stage.states.tail).zipIdx.map fun ((first, last), index) =>
    ⟨⟨stage.knot index, stage.knot (index + 1)⟩, first, last⟩

def Stage.nominalOn? (stage : Stage) (clip : Interval) : Option Interval :=
  hull? (stage.segments.filterMap fun segment => segment.nominalOn? clip)

theorem Stage.nominalOn_contains {stage : Stage} {piece : Segment} {clip enclosing : Interval} {time : ℚ}
    (projected : stage.nominalOn? clip = some enclosing) (fromStage : piece ∈ stage.segments)
    (inSegment : piece.time.contains time) (inClip : clip.contains time) : enclosing.contains (piece.at time) := by
  have within : (piece.time.intersection clip).contains time :=
    ⟨max_le inSegment.1 inClip.1, le_min inSegment.2 inClip.2⟩
  have ordered := within.1.trans within.2
  have actual : piece.nominalOn? clip = some ((piece.time.intersection clip).affine piece.slope piece.intercept) :=
    if_pos ordered
  exact hullContains projected (List.mem_filterMap.mpr ⟨piece, fromStage, actual⟩)
    (piece.nominalOn_contains actual inSegment inClip)

structure Point where
  time : ℚ
  nominalForcing : ℚ
  stageStateErrorUpper : ℚ
  forcingErrorUpper : ℚ
  forcingEnclosure : Interval
  deriving DecidableEq, Repr

structure StageEnclosure where
  stageIndex : Nat
  time : Interval
  nominalForcing : Interval
  stageStateErrorUpper : ℚ
  numericalForcingErrorUpper : ℚ
  forcingEnclosure : Interval
  deriving DecidableEq, Repr

structure Window where
  timeWindow : Interval
  stageEnclosures : List StageEnclosure
  nominalForcing : Interval
  forcingTimeVariationUpper : ℚ
  numericalForcingErrorUpper : ℚ
  stageStateErrorUpper : ℚ
  forcingErrorUpper : ℚ
  forcingEnclosure : Interval
  deriving DecidableEq, Repr

def Stage.point? (stage : Stage) (microStateIndex : Nat) (scale offset : ℚ) : Option Point := do
  let state ← stage.states[microStateIndex]?
  let center := scale * state + offset
  let radius := |scale| * stage.stateErrorUpper
  return ⟨stage.knot microStateIndex, center, stage.stateErrorUpper, radius, (⟨center, center⟩ : Interval).expand radius⟩

theorem Stage.point_contains {stage : Stage} {microStateIndex : Nat} {scale offset state actual : ℚ} {point : Point}
    (replayed : stage.point? microStateIndex scale offset = some point)
    (selected : stage.states[microStateIndex]? = some state) (error : |actual - state| ≤ stage.stateErrorUpper) :
    point.forcingEnclosure.contains (scale * actual + offset) := by
  obtain ⟨decoded, picked, output⟩ := Option.bind_eq_some_iff.mp replayed
  have same : decoded = state := Option.some.inj (picked.symm.trans selected)
  subst decoded
  cases Option.some.inj output
  have distance : |scale * actual + offset - (scale * state + offset)| ≤ |scale| * stage.stateErrorUpper := by
    rw [show scale * actual + offset - (scale * state + offset) = scale * (actual - state) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left error (abs_nonneg _)
  exact Interval.expand_contains ⟨le_rfl, le_rfl⟩ distance

def Stage.enclose? (stage : Stage) (stageIndex : Nat) (clip : Interval) (scale offset : ℚ) : Option StageEnclosure := do
  let states ← stage.nominalOn? clip
  let nominal := states.affine scale offset
  let radius := |scale| * stage.stateErrorUpper
  some ⟨stageIndex, clip, nominal, stage.stateErrorUpper, radius, nominal.expand radius⟩

theorem Stage.enclose_contains {stage : Stage} {stageIndex : Nat} {clip : Interval} {scale offset : ℚ}
    {row : StageEnclosure} {piece : Segment} {time actual : ℚ}
    (replayed : stage.enclose? stageIndex clip scale offset = some row)
    (fromStage : piece ∈ stage.segments) (inSegment : piece.time.contains time) (inClip : clip.contains time)
    (stateError : |actual - piece.at time| ≤ stage.stateErrorUpper) :
    row.forcingEnclosure.contains (scale * actual + offset) := by
  unfold Stage.enclose? at replayed
  obtain ⟨states, accepted, projected⟩ := Option.bind_eq_some_iff.mp replayed
  cases Option.some.inj projected
  exact Interval.affine_expand_contains (stage.nominalOn_contains accepted fromStage inSegment inClip) stateError

private def enclosures? (window : Interval) (scale offset : ℚ) :
    List Stage → Nat → Option (List StageEnclosure)
  | [], _ => some []
  | stage :: rest, index => do
    let clip := stage.time.intersection window
    let rows ← if clip.lower < clip.upper || (window.lower == window.upper && clip.lower == clip.upper) then
      (stage.enclose? index clip scale offset).map (fun row => [row])
      else some []
    if window.upper ≤ stage.time.upper then return rows
    return rows ++ (← enclosures? window scale offset rest (index + 1))

def encloseWindow? (stages : List Stage) (window : Interval) (center scale offset : ℚ) : Option Window := do
  let first ← stages.head?
  let last ← stages.getLast?
  if first.time.lower ≤ window.lower ∧ window.lower ≤ window.upper ∧ window.upper ≤ last.time.upper then
    let rows ← enclosures? window scale offset stages 0
    let nominal ← hull? (rows.map StageEnclosure.nominalForcing)
    let enclosing ← hull? (rows.map StageEnclosure.forcingEnclosure)
    let stateError := (rows.map StageEnclosure.stageStateErrorUpper).foldl max 0
    let numericalError := (rows.map StageEnclosure.numericalForcingErrorUpper).foldl max 0
    some ⟨window, rows, nominal, nominal.distanceUpper center, numericalError, stateError,
      enclosing.distanceUpper center, enclosing⟩
  else none

/-- The window's outer enclosure retains the bound of each selected stage. -/
theorem encloseWindow_contains_stage {stages : List Stage} {clip : Interval} {center scale offset : ℚ}
    {window : Window} {row : StageEnclosure} {value : ℚ}
    (replayed : encloseWindow? stages clip center scale offset = some window)
    (inWindow : row ∈ window.stageEnclosures) (inRow : row.forcingEnclosure.contains value) :
    window.forcingEnclosure.contains value := by
  unfold encloseWindow? at replayed
  obtain ⟨_, _, withFirst⟩ := Option.bind_eq_some_iff.mp replayed
  obtain ⟨_, _, branch⟩ := Option.bind_eq_some_iff.mp withFirst
  split at branch
  · obtain ⟨rows, _, withRows⟩ := Option.bind_eq_some_iff.mp branch
    obtain ⟨_, _, withNominal⟩ := Option.bind_eq_some_iff.mp withRows
    obtain ⟨_, built, output⟩ := Option.bind_eq_some_iff.mp withNominal
    cases Option.some.inj output
    exact hullContains built (List.mem_map_of_mem inWindow) inRow
  · simp at branch

/-- An admitted clipped segment and its state-error premise imply containment
    in the reported window, with no premise about independence of knot errors. -/
theorem encloseWindow_contains_actual {stages : List Stage} {clip stageClip : Interval} {center scale offset : ℚ}
    {window : Window} {row : StageEnclosure} {stage : Stage} {stageIndex : Nat} {piece : Segment} {time actual : ℚ}
    (replayed : encloseWindow? stages clip center scale offset = some window)
    (inWindow : row ∈ window.stageEnclosures)
    (stageReplayed : stage.enclose? stageIndex stageClip scale offset = some row)
    (fromStage : piece ∈ stage.segments) (inSegment : piece.time.contains time) (inClip : stageClip.contains time)
    (stateError : |actual - piece.at time| ≤ stage.stateErrorUpper) :
    window.forcingEnclosure.contains (scale * actual + offset) :=
  encloseWindow_contains_stage replayed inWindow (stage.enclose_contains stageReplayed fromStage inSegment inClip stateError)

/-- Project a knot from a separately checked contiguous stage trace. -/
def pointFromStages? (stages : List Stage) (stageIndex microStateIndex : Nat) (scale offset : ℚ) : Option Point := do
  let stage ← stages[stageIndex]?
  stage.point? microStateIndex scale offset

/-- Project a window from a separately checked contiguous stage trace. -/
def windowFromStages? (stages : List Stage) (lower upper center scale offset : ℚ) : Option Window :=
  encloseWindow? stages ⟨lower, upper⟩ center scale offset

inductive CheckedOriginal (packet : List UInt8) (limits : Limits) where
  | single {claim} : AffineMultirateSource.OriginalCertificate packet limits claim → CheckedOriginal packet limits
  | two {claim} : AffineMultirateTwoStepSource.OriginalCertificate packet limits claim → CheckedOriginal packet limits

def checkOriginal? (packet : List UInt8) (limits : Limits) : Option (CheckedOriginal packet limits) :=
  match (AffineMultirateSource.decodeBytes AffineMultirateSource.decodePacket packet limits).attach with
  | some ⟨claim, decoded⟩ =>
    if valid : AffineMultirateSource.Valid claim then some (.single ⟨claim, decoded, rfl, valid⟩) else none
  | none => do
    let ⟨claim, decoded⟩ ←
      (AffineMultirateTwoStepSource.decodeBytes AffineMultirateTwoStepSource.decodePacket packet limits).attach
    if valid : AffineMultirateTwoStepSource.Valid claim then some (.two ⟨claim, decoded, rfl, valid⟩) else none

theorem CheckedOriginal.source_meaning {packet limits} (checked : CheckedOriginal packet limits) :
    (∃ claim, AffineMultirateSource.Meaning packet limits claim ∧ AffineMultirateSource.Claim.correct claim) ∨
    (∃ claim, AffineMultirateTwoStepSource.Meaning packet limits claim ∧ AffineMultirateTwoStepSource.Claim.correct claim) := by
  cases checked with
  | single certificate => exact Or.inl ⟨_, certificate.sound⟩
  | two certificate => exact Or.inr ⟨_, certificate.sound⟩

def CheckedOriginal.finalError {packet limits} : CheckedOriginal packet limits → ℚ
  | .single (claim := claim) _ => claim.trajectoryError
  | .two (claim := claim) _ => claim.second.trajectoryError

private def firstStage (claim : AffineMultirateSource.Claim) : Stage :=
  ⟨⟨0, 1 / 2⟩, [0, claim.fastMidpoint, claim.fastFinal], claim.trajectoryError⟩

/-- Derive the stage coordinates, exact samples and cumulative branch radii
    fixed by the original decoders. The second stage has a different ratio. -/
def checkedStages {packet limits} : CheckedOriginal packet limits → List Stage
  | .single (claim := claim) _ => [firstStage claim]
  | .two (claim := claim) _ => [firstStage claim.first,
      ⟨⟨1 / 2, 3 / 4⟩, [claim.first.fastFinal, claim.second.fastFinal], claim.second.trajectoryError⟩]

def point? {packet limits} (certificate : CheckedOriginal packet limits)
    (stageIndex microStateIndex : Nat) (scale offset : ℚ) : Option Point :=
  pointFromStages? (checkedStages certificate) stageIndex microStateIndex scale offset

def window? {packet limits} (certificate : CheckedOriginal packet limits)
    (lower upper center scale offset : ℚ) : Option Window :=
  windowFromStages? (checkedStages certificate) lower upper center scale offset

#print axioms Stage.enclose_contains
#print axioms Stage.point_contains
#print axioms encloseWindow_contains_stage
#print axioms encloseWindow_contains_actual
#print axioms CheckedOriginal.source_meaning

end GeoLean.Dynamics.AffineForcingWindow

import GeoLean.Coupling.WaterCarbonFeedbackDynamics
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Data.List.Sort

/-! Reconstruct the shared-knot paths of the three registered feedback runs.
Endpoint proofs are indexed by these runs and the same original vector field. -/
namespace GeoLean.Coupling.WaterCarbonFeedbackRuns

open GeoLean.Coupling.WaterCarbonFeedbackDynamics (Model TrialDynamics checkTrial)
open GeoLean.Coupling.WaterCarbonFeedbackModel (Run)
open GeoLean.Coupling.WaterCarbonFeedbackOriginals (Original)
open GeoLean.Coupling.WaterCarbonFeedbackStock (Trial CommonBaseline)
open GeoLean.Validation.SharedSystematicConsistency (Band realBand)
open Set

abbrev Point := ℚ × ℚ
abbrev RealPoint := ℝ × ℝ

noncomputable def Point.real (point : Point) : RealPoint := ((point.1 : ℝ), (point.2 : ℝ))

structure Segment where
  interval : Band
  left : Point
  right : Point
  deriving DecidableEq

def Linked : List Segment → Prop
  | [] | [_] => True
  | left :: right :: rest =>
    left.interval.2 = right.interval.1 ∧ left.right = right.left ∧ Linked (right :: rest)

private def join (samples : List (ℚ × Point)) : List Segment :=
  List.zipWith (fun left right => ⟨(left.1, right.1), left.2, right.2⟩) samples samples.tail

private theorem join_linked (samples : List (ℚ × Point)) : Linked (join samples) := by
  induction samples with
  | nil => trivial
  | cons left tail ih =>
    cases tail with
    | nil => trivial
    | cons middle tail =>
      cases tail with
      | nil => trivial
      | cons right tail => exact ⟨rfl, rfl, ih⟩

private def interpolateFrom? (time : ℚ) (left : ℚ × ℚ) : List (ℚ × ℚ) → Option ℚ
  | [] => none
  | right :: rest =>
    if time ≤ right.1 then do
      guard (left.1 ≤ time ∧ left.1 < right.1)
      return left.2 + (time - left.1) / (right.1 - left.1) * (right.2 - left.2)
    else interpolateFrom? time right rest

private def interpolate? (samples : List (ℚ × ℚ)) (time : ℚ) : Option ℚ := do
  let left :: rest := samples | none
  interpolateFrom? time left rest

private def ordered (segments : List Segment) : Bool :=
  segments.all fun segment => decide (segment.interval.1 < segment.interval.2)

private def maxKnots := 257

private def segmentsWith (sort : List ℚ → List ℚ) (run : Run) : Option (List Segment) := do
  guard (run.waterSamples.length ≤ maxKnots ∧ run.carbonSamples.length ≤ maxKnots)
  let keys := sort (run.waterSamples.map Prod.fst ++ run.carbonSamples.map Prod.fst).eraseDups
  guard (keys.length ≤ maxKnots)
  let samples ← keys.mapM fun time => do
    let water ← interpolate? run.waterSamples time
    let carbon ← interpolate? run.carbonSamples time
    return (time, (water, carbon))
  let segments := join samples
  let first ← segments.head?
  let last ← segments.getLast?
  guard (ordered segments = true ∧ first.interval.1 = run.horizon.1 ∧ last.interval.2 = run.horizon.2 ∧
    first.left = run.opening ∧ last.right = run.terminal)
  return segments

def segments? (run : Run) : Option (List Segment) :=
  segmentsWith (fun keys => keys.mergeSort fun a b => decide (a ≤ b)) run

/-- The structural sort permits kernel reduction on the bounded knot list. -/
def kernelSegments? (run : Run) : Option (List Segment) :=
  segmentsWith (List.insertionSort (· ≤ ·)) run

theorem kernelSegments_exact (run : Run) : kernelSegments? run = segments? run := by
  have sortExact : (List.insertionSort (· ≤ ·) : List ℚ → List ℚ) =
      (fun keys => keys.mergeSort fun a b => decide (a ≤ b)) := by
    funext keys
    exact (List.mergeSort_eq_insertionSort (· ≤ ·) keys).symm
  simp only [kernelSegments?, segments?, sortExact]

theorem segments_cover {run : Run} {segments : List Segment}
    (decoded : segments? run = some segments) :
    Linked segments ∧
      (∀ row ∈ segments, row.interval.1 < row.interval.2) ∧
      (segments.head?.map fun row => (row.interval.1, row.left)) = some (run.horizon.1, run.opening) ∧
      (segments.getLast?.map fun row => (row.interval.2, row.right)) = some (run.horizon.2, run.terminal) := by
  unfold segments? segmentsWith at decoded
  obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨samples, _, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨first, start, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨last, finish, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨verified, guardProof, result⟩ := Option.bind_eq_some_iff.mp tail
  cases verified
  obtain ⟨steps, lo, hi, opening, terminal⟩ := (Option.guard_eq_some' ()).mp guardProof
  rw [← Option.some.inj result]
  refine ⟨join_linked samples, ?_, ?_, ?_⟩
  · simpa only [ordered, List.all_eq_true, decide_eq_true_eq] using steps
  · simp only [start, Option.map_some, lo, opening]
  · simp only [finish, Option.map_some, hi, terminal]

inductive Role where
  | baseline | changedWater | changedCarbon
  deriving DecidableEq, Repr

def sourceRun (water carbon : Trial) : Role → Run
  | .baseline => water.model.operands.baseline
  | .changedWater => water.model.operands.changed
  | .changedCarbon => carbon.model.operands.changed

structure Registered (water carbon : Trial) (original : Original) where
  same : CommonBaseline water carbon
  waterDynamics : TrialDynamics water original
  carbonDynamics : TrialDynamics carbon original
  sameModel : waterDynamics.checked.model = carbonDynamics.checked.model
  sameDatum : waterDynamics.datum = carbonDynamics.datum
  sameRun : water.model.operands.baseline = carbon.model.operands.baseline
  sameTolerance : water.model.operands.endpointTolerance = carbon.model.operands.endpointTolerance
  paths : Role → List Segment
  checked : ∀ role, segments? (sourceRun water carbon role) = some (paths role)

/-- Assemble the same registered paths using the separately retained
admissions for the baseline and the two changed runs. -/
def Registered.fromPaths {water carbon : Trial} {original : Original}
    (same : CommonBaseline water carbon)
    (wd : TrialDynamics water original) (cd : TrialDynamics carbon original)
    (model : wd.checked.model = cd.checked.model ∧ wd.datum = cd.datum)
    (plan : water.model.operands.baseline = carbon.model.operands.baseline ∧
      water.model.operands.endpointTolerance = carbon.model.operands.endpointTolerance)
    {base wet stock : List Segment}
    (baseline : segments? (sourceRun water carbon .baseline) = some base)
    (changedWater : segments? (sourceRun water carbon .changedWater) = some wet)
    (changedCarbon : segments? (sourceRun water carbon .changedCarbon) = some stock) :
    Registered water carbon original :=
  ⟨same, wd, cd, model.1, model.2, plan.1, plan.2,
   (fun | .baseline => base | .changedWater => wet | .changedCarbon => stock),
   (fun | .baseline => baseline | .changedWater => changedWater | .changedCarbon => changedCarbon)⟩

inductive Failure where
  | baselineMismatch | modelRejected | segmentRejected
  deriving DecidableEq, Repr

private def checkSegments (run : Run) : Except Failure {path : List Segment // segments? run = some path} :=
  match (segments? run).attach with
  | none => .error .segmentRejected
  | some path => .ok path

private theorem attachExact {result : Option (List Segment)} {path : List Segment}
    (exact : result = some path) : result.attach = some ⟨path, exact⟩ := by
  subst result
  rfl

private theorem checkSegments_exact {run : Run} {path : List Segment}
    (exact : segments? run = some path) :
    checkSegments run = .ok ⟨path, exact⟩ := by
  simp only [checkSegments, attachExact exact]

def check (water carbon : Trial) (original : Original) : Except Failure (Registered water carbon original) := do
  if same : CommonBaseline water carbon then
    let wd ← (checkTrial water original).mapError fun _ => Failure.modelRejected
    let cd ← (checkTrial carbon original).mapError fun _ => Failure.modelRejected
    if checkedModel : wd.checked.model = cd.checked.model ∧ wd.datum = cd.datum then
      if exact : water.model.operands.baseline = carbon.model.operands.baseline ∧
          water.model.operands.endpointTolerance = carbon.model.operands.endpointTolerance then
        let ⟨_, baseline⟩ ← checkSegments (sourceRun water carbon .baseline)
        let ⟨_, changedWater⟩ ← checkSegments (sourceRun water carbon .changedWater)
        let ⟨_, changedCarbon⟩ ← checkSegments (sourceRun water carbon .changedCarbon)
        return Registered.fromPaths same wd cd checkedModel exact baseline changedWater changedCarbon
      else .error .baselineMismatch
    else .error .modelRejected
  else .error .baselineMismatch

theorem Registered.fromPaths_exact {water carbon : Trial} {original : Original}
    (same : CommonBaseline water carbon)
    {wd : TrialDynamics water original} {cd : TrialDynamics carbon original}
    (waterModel : checkTrial water original = .ok wd) (carbonModel : checkTrial carbon original = .ok cd)
    (model : wd.checked.model = cd.checked.model ∧ wd.datum = cd.datum)
    (plan : water.model.operands.baseline = carbon.model.operands.baseline ∧
      water.model.operands.endpointTolerance = carbon.model.operands.endpointTolerance)
    {base wet stock : List Segment}
    (baseline : segments? (sourceRun water carbon .baseline) = some base)
    (changedWater : segments? (sourceRun water carbon .changedWater) = some wet)
    (changedCarbon : segments? (sourceRun water carbon .changedCarbon) = some stock) :
    check water carbon original =
      .ok (Registered.fromPaths same wd cd model plan baseline changedWater changedCarbon) := by
  simp only [check, dif_pos same, waterModel, carbonModel, Except.mapError, Bind.bind, Except.bind,
    dif_pos model, dif_pos plan, checkSegments_exact baseline, checkSegments_exact changedWater,
    checkSegments_exact changedCarbon, Pure.pure, Except.pure]

private def stagedSegments (run : Run) : Option {path : List Segment // segments? run = some path} :=
  (kernelSegments? run).attach.map fun path =>
    ⟨path.val, (kernelSegments_exact run).symm.trans path.property⟩

/-- Build the registered replay result from checked controls, separately
retaining the vector field and each original trajectory's merged knots. -/
def Registered.fromStages (water carbon : Trial) (original : Original) :
    Option {admitted : Registered water carbon original // check water carbon original = .ok admitted} := do
  if same : CommonBaseline water carbon then
    let ⟨wd, waterExact⟩ ← TrialDynamics.fromOriginal water original
    let ⟨cd, carbonExact⟩ ← TrialDynamics.fromOriginal carbon original
    if model : wd.checked.model = cd.checked.model ∧ wd.datum = cd.datum then
      if plan : water.model.operands.baseline = carbon.model.operands.baseline ∧
          water.model.operands.endpointTolerance = carbon.model.operands.endpointTolerance then
        let ⟨_, baseline⟩ ← stagedSegments (sourceRun water carbon .baseline)
        let ⟨_, changedWater⟩ ← stagedSegments (sourceRun water carbon .changedWater)
        let ⟨_, changedCarbon⟩ ← stagedSegments (sourceRun water carbon .changedCarbon)
        let registered := Registered.fromPaths same wd cd model plan baseline changedWater changedCarbon
        return ⟨registered, Registered.fromPaths_exact same waterExact carbonExact model plan
          baseline changedWater changedCarbon⟩
      else none
    else none
  else none

#print axioms kernelSegments_exact
#print axioms Registered.fromPaths_exact

def Registered.run {water carbon original} (_ : Registered water carbon original) (role : Role) : Run :=
  sourceRun water carbon role

def Registered.model {water carbon original} (checked : Registered water carbon original) : Model :=
  checked.waterDynamics.checked.model

theorem Registered.path_covers {water carbon original} (checked : Registered water carbon original)
    (role : Role) :
    Linked (checked.paths role) ∧
      (∀ row ∈ checked.paths role, row.interval.1 < row.interval.2) ∧
      ((checked.paths role).head?.map fun row => (row.interval.1, row.left)) =
        some ((checked.run role).horizon.1, (checked.run role).opening) ∧
      ((checked.paths role).getLast?.map fun row => (row.interval.2, row.right)) =
        some ((checked.run role).horizon.2, (checked.run role).terminal) :=
  segments_cover (checked.checked role)

def Registered.Solution {water carbon original} (checked : Registered water carbon original)
    (role : Role) (state : ℝ → RealPoint) : Prop :=
  let run := checked.run role
  let start : ℝ := run.horizon.1
  let finish : ℝ := run.horizon.2
  ContinuousOn state (Icc start finish) ∧ state start = Point.real run.opening ∧
    (∀ t ∈ Icc start finish, checked.model.inDomain (state t)) ∧
    ∀ t ∈ Ico start finish,
      HasDerivWithinAt state (checked.model.rhsReal (state t)) (Ici t) t

/-- Error evidence requires solution existence and verified terminal errors
for the selected original trajectory and role. -/
structure EndpointError {water carbon original} (checked : Registered water carbon original) (role : Role) where
  weighted : ℚ
  nonnegative : 0 ≤ weighted
  existence : ∃ state, checked.Solution role state
  controlled : ∀ state, checked.Solution role state →
    let candidate := Point.real (checked.run role).terminal
    let finish : ℝ := (checked.run role).horizon.2
    |(state finish).1 - candidate.1| ≤ (weighted * checked.model.water.scale : ℚ) ∧
    |(state finish).2 - candidate.2| ≤ (weighted * checked.model.carbon.scale : ℚ)

def Registered.admittedEndpointBands {water carbon original} (checked : Registered water carbon original)
    (role : Role) (weighted : ℚ) : Option (Band × Band) :=
  let terminal := (checked.run role).terminal
  let tolerance := water.model.operands.endpointTolerance
  let waterRadius := weighted * checked.model.water.scale
  let carbonRadius := weighted * checked.model.carbon.scale
  if waterRadius ≤ tolerance.1 ∧ carbonRadius ≤ tolerance.2 then
    some ((terminal.1 - waterRadius, terminal.1 + waterRadius),
      (terminal.2 - carbonRadius, terminal.2 + carbonRadius))
  else none

def EndpointError.admittedBands {water carbon original role} {checked : Registered water carbon original}
    (error : EndpointError checked role) : Option (Band × Band) :=
  checked.admittedEndpointBands role error.weighted

theorem within_realBand {center radius : ℚ} {actual : ℝ}
    (bounded : |actual - (center : ℝ)| ≤ (radius : ℝ)) :
    actual ∈ realBand (center - radius, center + radius) := by
  obtain ⟨lower, upper⟩ := abs_le.mp bounded
  simp only [realBand, mem_Icc, Rat.cast_sub, Rat.cast_add]
  constructor <;> linarith only [lower, upper]

theorem EndpointError.admittedBands_sound {water carbon original role} {checked : Registered water carbon original}
    (error : EndpointError checked role) {bands : Band × Band} (admitted : error.admittedBands = some bands)
    {state : ℝ → RealPoint} (solution : checked.Solution role state) :
    let finish : ℝ := (checked.run role).horizon.2
    (state finish).1 ∈ realBand bands.1 ∧ (state finish).2 ∈ realBand bands.2 := by
  unfold EndpointError.admittedBands Registered.admittedEndpointBands at admitted
  dsimp only at admitted
  split at admitted
  · rw [← Option.some.inj admitted]
    exact ⟨within_realBand (error.controlled state solution).1, within_realBand (error.controlled state solution).2⟩
  · contradiction

end GeoLean.Coupling.WaterCarbonFeedbackRuns

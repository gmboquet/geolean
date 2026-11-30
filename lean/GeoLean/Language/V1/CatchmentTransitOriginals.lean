import GeoLean.Language.V1.CatchmentBudgetOriginals
import GeoLean.Validation.SharedSystematicConsistency
import Mathlib.Tactic.Ring

/-! GC038/EC155 checks a two-path, conservative outlet on the original issued
support. Tracer and independently held age observations constrain the same
mixture fraction. -/
namespace GeoLean.Language.V1.CatchmentTransitOriginals

open GeoLean.Wire GeoLean.Language.V1.CatchmentBudgetOriginals
open GeoLean.Validation.SharedSystematicConsistency (Band realBand)

private def cut (left right : Band) : Band :=
  (max left.1 right.1, min left.2 right.2)

private theorem mem_cut (left right : Band) (fraction : ℝ) :
    fraction ∈ realBand (cut left right) ↔ fraction ∈ realBand left ∧ fraction ∈ realBand right := by
  simp only [realBand, cut, Set.mem_Icc, Rat.cast_max, Rat.cast_min, max_le_iff, le_min_iff]
  tauto

private def below (support : Band) (offset loading limit : ℚ) : Band :=
  let boundary := (limit - offset) / loading
  if 0 < loading then (support.1, min support.2 boundary)
  else if loading < 0 then (max support.1 boundary, support.2)
  else if offset ≤ limit then support else (1, 0)

private theorem mem_below (support : Band) (offset loading limit : ℚ) (fraction : ℝ) :
    fraction ∈ realBand (below support offset loading limit) ↔
      fraction ∈ realBand support ∧ (offset : ℝ) + (loading : ℝ) * fraction ≤ limit := by
  by_cases positive : 0 < loading
  · have sign : (0 : ℝ) < loading := by exact_mod_cast positive
    simp only [below, if_pos positive, realBand, Set.mem_Icc, Rat.cast_min, Rat.cast_div,
      Rat.cast_sub, le_min_iff, le_div_iff₀ sign, mul_comm fraction (loading : ℝ)]
    constructor
    · rintro ⟨lo, hi, bound⟩
      exact ⟨⟨lo, hi⟩, by linarith only [bound]⟩
    · rintro ⟨⟨lo, hi⟩, bound⟩
      exact ⟨lo, hi, by linarith only [bound]⟩
  · by_cases negative : loading < 0
    · have sign : (loading : ℝ) < 0 := by exact_mod_cast negative
      simp only [below, if_neg positive, if_pos negative, realBand, Set.mem_Icc, Rat.cast_max,
        Rat.cast_div, Rat.cast_sub, max_le_iff, div_le_iff_of_neg' sign]
      constructor
      · rintro ⟨⟨lo, bound⟩, hi⟩
        exact ⟨⟨lo, hi⟩, by linarith only [bound]⟩
      · rintro ⟨⟨lo, hi⟩, bound⟩
        exact ⟨⟨lo, by linarith only [bound]⟩, hi⟩
    · have zero : loading = 0 := le_antisymm (le_of_not_gt positive) (le_of_not_gt negative)
      by_cases fits : offset ≤ limit
      · have within : (offset : ℝ) ≤ limit := by exact_mod_cast fits
        simp [below, zero, fits, within]
      · have outside : ¬ (offset : ℝ) ≤ limit := by exact_mod_cast fits
        simp only [below, zero, Rat.cast_zero, zero_mul, add_zero, lt_irrefl, if_false, if_neg fits,
          outside, and_false, iff_false]
        intro empty
        have lo : (1 : ℝ) ≤ fraction := by simpa [realBand] using empty.1
        have hi : fraction ≤ (0 : ℝ) := by simpa [realBand] using empty.2
        exact (by norm_num : ¬ (1 : ℝ) ≤ 0) (lo.trans hi)

private def possible (support : Band) : Option Band :=
  if support.1 ≤ support.2 then some support else none

private theorem possible_exact (support : Band) (fraction : ℝ) :
    (match possible support with | some band => fraction ∈ realBand band | none => False) ↔
      fraction ∈ realBand support := by
  by_cases ordered : support.1 ≤ support.2
  · simp [possible, ordered]
  · simp only [possible, if_neg ordered, false_iff]
    exact fun held => ordered (by exact_mod_cast held.1.trans held.2)

private def tracerCut (support old young held : Band) : Band :=
  let lower := below support old.1 (young.1 - old.1) held.2
  below lower (-old.2) (old.2 - young.2) (-held.1)

def heldSupport (support old young : Band) (tracer age : Option Band) : Option Band :=
  let calibrated := (tracer.map (tracerCut support old young)).getD support
  possible ((age.map (cut calibrated)).getD calibrated)

/-- The retained fractions satisfy both affine tracer inequalities and the
independent age constraint simultaneously. An absent readout adds no constraint. -/
theorem heldSupport_exact (support old young : Band) (tracer age : Option Band) (fraction : ℝ) :
    (match heldSupport support old young tracer age with
     | some band => fraction ∈ realBand band
     | none => False) ↔
    fraction ∈ realBand support ∧
    (match tracer with
     | some band =>
       (old.1 : ℝ) + ((young.1 : ℝ) - old.1) * fraction ≤ (band.2 : ℝ) ∧
       (band.1 : ℝ) ≤ (old.2 : ℝ) + ((young.2 : ℝ) - old.2) * fraction
     | none => True) ∧
    (match age with | some band => fraction ∈ realBand band | none => True) := by
  have exactTracer (band : Band) :
      fraction ∈ realBand (tracerCut support old young band) ↔
        fraction ∈ realBand support ∧
        (old.1 : ℝ) + ((young.1 : ℝ) - old.1) * fraction ≤ (band.2 : ℝ) ∧
        (band.1 : ℝ) ≤ (old.2 : ℝ) + ((young.2 : ℝ) - old.2) * fraction := by
    rw [tracerCut, mem_below, mem_below]
    push_cast
    constructor
    · rintro ⟨⟨first, second⟩, third⟩
      exact ⟨first, second, by linarith only [third]⟩
    · rintro ⟨first, second, third⟩
      exact ⟨⟨first, second⟩, by linarith only [third]⟩
  cases tracer <;> cases age <;>
    simp only [heldSupport, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
      possible_exact, mem_cut, exactTracer, true_and, and_true, and_assoc]

def blend (old young fraction : ℝ) : ℝ := old + (young - old) * fraction

private theorem blend_monotone {a b c d fraction : ℝ} (older : a ≤ c) (younger : b ≤ d)
    (nonnegative : 0 ≤ fraction) (atMostOne : fraction ≤ 1) :
    blend a b fraction ≤ blend c d fraction := by
  have first := mul_le_mul_of_nonneg_right older (sub_nonneg.mpr atMostOne)
  have second := mul_le_mul_of_nonneg_right younger nonnegative
  unfold blend
  linarith only [first, second]

private theorem lerp_contained {lower upper weight : ℝ} (ordered : lower ≤ upper)
    (nonnegative : 0 ≤ weight) (atMostOne : weight ≤ 1) :
    lower ≤ blend lower upper weight ∧ blend lower upper weight ≤ upper := by
  have positiveWidth : 0 ≤ upper - lower := sub_nonneg.mpr ordered
  have lowerShift := mul_nonneg positiveWidth nonnegative
  have upperShift := mul_le_mul_of_nonneg_left atMostOne positiveWidth
  unfold blend
  constructor <;> linarith only [lowerShift, upperShift]

/-- Under the rectangular source premise, an outlet concentration overlap
has a joint realization using the same fraction and one source reading per path. -/
theorem tracerRealization_iff (old young measured : Band) (fraction : ℝ)
    (oldOrdered : old.1 ≤ old.2) (youngOrdered : young.1 ≤ young.2) (measuredOrdered : measured.1 ≤ measured.2)
    (nonnegative : 0 ≤ fraction) (atMostOne : fraction ≤ 1) :
    (∃ older ∈ realBand old, ∃ younger ∈ realBand young, blend older younger fraction ∈ realBand measured) ↔
      blend old.1 young.1 fraction ≤ (measured.2 : ℝ) ∧ (measured.1 : ℝ) ≤ blend old.2 young.2 fraction := by
  constructor
  · rintro ⟨older, oldBand, younger, youngBand, observed⟩
    exact ⟨(blend_monotone oldBand.1 youngBand.1 nonnegative atMostOne).trans observed.2,
      observed.1.trans (blend_monotone oldBand.2 youngBand.2 nonnegative atMostOne)⟩
  · rintro ⟨lowerFits, upperFits⟩
    let lo := blend (old.1 : ℝ) (young.1 : ℝ) fraction
    let hi := blend (old.2 : ℝ) (young.2 : ℝ) fraction
    have oldOrder : (old.1 : ℝ) ≤ (old.2 : ℝ) := by exact_mod_cast oldOrdered
    have youngOrder : (young.1 : ℝ) ≤ (young.2 : ℝ) := by exact_mod_cast youngOrdered
    have measuredOrder : (measured.1 : ℝ) ≤ (measured.2 : ℝ) := by exact_mod_cast measuredOrdered
    let reading := max lo (measured.1 : ℝ)
    have loToReading : lo ≤ reading := le_max_left _ _
    have readingToHi : reading ≤ hi := max_le (blend_monotone oldOrder youngOrder nonnegative atMostOne) upperFits
    have inMeasured : reading ∈ realBand measured :=
      ⟨le_max_right _ _, max_le lowerFits measuredOrder⟩
    by_cases constant : lo = hi
    · have same : reading = lo := le_antisymm (constant ▸ readingToHi) loToReading
      refine ⟨old.1, ⟨le_rfl, oldOrder⟩, young.1, ⟨le_rfl, youngOrder⟩, ?_⟩
      change lo ∈ realBand measured
      simpa only [same] using inMeasured
    · have width : 0 < hi - lo := sub_pos.mpr (lt_of_le_of_ne (loToReading.trans readingToHi) constant)
      let weight := (reading - lo) / (hi - lo)
      have lowerWeight : 0 ≤ weight := div_nonneg (sub_nonneg.mpr loToReading) width.le
      have upperWeight : weight ≤ 1 := (div_le_iff₀ width).mpr (by linarith only [readingToHi])
      let older := blend (old.1 : ℝ) (old.2 : ℝ) weight
      let younger := blend (young.1 : ℝ) (young.2 : ℝ) weight
      have reconstructed : blend older younger fraction = reading := by
        calc
          blend older younger fraction = lo + (hi - lo) * weight := by
            dsimp [older, younger, lo, hi, blend]
            ring
          _ = reading := by
            dsimp [weight]
            rw [mul_comm (hi - lo), div_mul_cancel₀ _ (ne_of_gt width)]
            ring
      refine ⟨older, lerp_contained oldOrder lowerWeight upperWeight, younger,
        lerp_contained youngOrder lowerWeight upperWeight, ?_⟩
      simpa only [reconstructed] using inMeasured

theorem heldSupport_realization_iff (support old young measured : Band) (age : Option Band) (fraction : ℝ)
    (oldOrdered : old.1 ≤ old.2) (youngOrdered : young.1 ≤ young.2) (measuredOrdered : measured.1 ≤ measured.2)
    (nonnegative : 0 ≤ fraction) (atMostOne : fraction ≤ 1) :
    (match heldSupport support old young (some measured) age with
     | some band => fraction ∈ realBand band
     | none => False) ↔ fraction ∈ realBand support ∧
      (∃ older ∈ realBand old, ∃ younger ∈ realBand young, blend older younger fraction ∈ realBand measured) ∧
      (match age with | some band => fraction ∈ realBand band | none => True) := by
  rw [heldSupport_exact, tracerRealization_iff old young measured fraction oldOrdered youngOrdered measuredOrdered
    nonnegative atMostOne]
  rfl

/-- The same retained fraction realizes the held tracer band with nonnegative
path volumes and conservative tracer mass. The age constraint still applies
to that fraction. The underlying path and measurement premises are explicit. -/
theorem heldSupport_conservativeRealization (support old young measured : Band) (age : Option Band)
    (fraction discharge : ℝ) (oldOrdered : old.1 ≤ old.2) (youngOrdered : young.1 ≤ young.2)
    (measuredOrdered : measured.1 ≤ measured.2) (nonnegative : 0 ≤ fraction) (atMostOne : fraction ≤ 1)
    (positiveDischarge : 0 < discharge)
    (retained : match heldSupport support old young (some measured) age with
      | some band => fraction ∈ realBand band | none => False) :
    ∃ older ∈ realBand old, ∃ younger ∈ realBand young,
      let oldWater := discharge * (1 - fraction)
      let youngWater := discharge * fraction
      0 ≤ oldWater ∧ 0 ≤ youngWater ∧ oldWater + youngWater = discharge ∧
      (older * oldWater + younger * youngWater) / discharge ∈ realBand measured ∧
      (match age with | some band => fraction ∈ realBand band | none => True) := by
  rcases (heldSupport_realization_iff support old young measured age fraction
    oldOrdered youngOrdered measuredOrdered nonnegative atMostOne).mp retained with
    ⟨_, ⟨older, oldBand, younger, youngBand, tracer⟩, ageReadout⟩
  have mass : older * (discharge * (1 - fraction)) + younger * (discharge * fraction) =
      blend older younger fraction * discharge := by unfold blend; ring
  refine ⟨older, oldBand, younger, youngBand,
    mul_nonneg positiveDischarge.le (sub_nonneg.mpr atMostOne),
    mul_nonneg positiveDischarge.le nonnegative, by ring, ?_, ?_⟩
  · rw [mass, mul_div_cancel_right₀ _ positiveDischarge.ne']
    exact tracer
  · cases age <;> exact ageReadout

private def enumOf (shape : String) (cases : List String) (value : Value) : Option String := do
  let (name, []) ← variant? shape value | none
  guard (name ∈ cases)
  return name

private def enumAt (rows : Object) (key shape : String) (cases : List String) : Option String :=
  Fields.field? rows key >>= enumOf shape cases

private def textArrayAt (rows : Object) (key : String) : Option (List String) := do
  let array ← Fields.field? rows key >>= Fields.object? ["kind", "items"]
  Fields.field? array "kind" >>= Fields.literal? "array"
  Fields.field? array "items" >>= Fields.array? string?

private abbrev QuantityDecoder := Object → String → String → Option ℚ

private def band? (decode : QuantityDecoder) (shape unit : String) (value : Value) : Option Band := do
  let fields ← record? shape ["lower", "upper"] value
  return (← decode fields "lower" unit, ← decode fields "upper" unit)

private def bandAt (decode : QuantityDecoder) (rows : Object) (key shape unit : String) : Option Band :=
  Fields.field? rows key >>= band? decode shape unit

private def stateNames := ["Wet", "Dry", "ManagedIntervention"]

structure AgeBin where
  path : String
  ages : Band
  deriving Repr, DecidableEq

private def ageBinAt (decode : QuantityDecoder) (rows : Object) (key : String) : Option AgeBin := do
  let bin ← recordAt rows key "AgeBin" ["path_id", "lower", "upper"]
  return ⟨← stringAt bin "path_id", (← decode bin "lower" "s", ← decode bin "upper" "s")⟩

private structure Target where
  window : Window
  state : String
  campaign : String
  tracer : String
  basis : String
  young : AgeBin
  old : AgeBin
  deriving DecidableEq

private def targetAt (rows : Object) (key : String) : Option Target := do
  let target ← recordAt rows key "TracerTarget"
    ["outlet", "hydrologic_state", "campaign_id", "tracer_id", "nonreactive_basis_id", "young", "old"]
  return ⟨← windowAt target "outlet", ← enumAt target "hydrologic_state" "HydrologicState" stateNames,
    ← stringAt target "campaign_id", ← stringAt target "tracer_id", ← stringAt target "nonreactive_basis_id",
    ← ageBinAt quantityAt target "young", ← ageBinAt quantityAt target "old"⟩

private structure TracerInputs where
  target : Target
  lineage : String
  available : ℚ
  young : Band
  old : Band

private def concentrationAt (rows : Object) (key : String) : Option Band :=
  bandAt quantityAt rows key "ConcentrationBand" "kg/m^3"

private def tracerInputs (rows : Object) : Option TracerInputs := do
  let value ← recordAt rows "tracer_inputs" "TracerInputs" ["target", "lineage", "available_at", "young", "old"]
  return ⟨← targetAt value "target", ← stringAt value "lineage", ← quantityAt value "available_at" "s",
    ← concentrationAt value "young", ← concentrationAt value "old"⟩

private structure Issue where
  target : Target
  role : String
  release : String
  outletRelease : String
  lineage : String
  original : Bool
  published : ℚ
  latest : ℚ
  campaigns : List String
  catchments : List String
  water : ℚ
  youngFraction : Band

private def issueAt (rows : Object) (key : String) : Option Issue := do
  let value ← recordAt rows key "TransitIssue" ["target", "fit_type", "release_id", "outlet_release_id", "fit_lineage",
    "original_issue", "published_at", "latest_input_at", "fitted_campaigns", "fitted_catchments", "outlet_water",
    "young_fraction"]
  return ⟨← targetAt value "target", ← enumAt value "fit_type" "FitType" ["PathwayModel", "TracerFree"],
    ← stringAt value "release_id", ← stringAt value "outlet_release_id", ← stringAt value "fit_lineage",
    ← boolAt value "original_issue", ← quantityAt value "published_at" "s", ← quantityAt value "latest_input_at" "s",
    ← textArrayAt value "fitted_campaigns", ← textArrayAt value "fitted_catchments",
    ← quantityAt value "outlet_water" "m^3", ← bandAt quantityAt value "young_fraction" "FractionBand" "1"⟩

private structure Observation where
  target : Target
  lineage : String
  method : String
  custody : ℚ

private def observationKeys := ["target", "lineage", "method_id", "custody_at"]

private def observation (rows : Object) : Option Observation := do
  return ⟨← targetAt rows "target", ← stringAt rows "lineage", ← stringAt rows "method_id",
    ← quantityAt rows "custody_at" "s"⟩

private inductive TracerEvidence where
  | screened (band : Band)
  | detectionLimited (limit : ℚ)
  | unavailable

private def heldTracer (rows : Object) : Option (Observation × TracerEvidence) := do
  let held ← recordAt rows "held_tracer" "HeldTracer" (observationKeys ++ ["evidence"])
  let observed ← observation held
  let evidence ← Fields.field? held "evidence" >>= variant? "TracerEvidence"
  match evidence with
  | ("Screened", [band]) => return (observed, .screened (← band? quantityAt "ConcentrationBand" "kg/m^3" band))
  | ("DetectionLimited", [limit]) => return (observed, .detectionLimited (← quantity? "kg/m^3" limit))
  | ("Unavailable", []) => return (observed, .unavailable)
  | _ => none

private def heldAge (rows : Object) : Option (Option (Observation × Band)) := do
  match ← Fields.field? rows "held_age" >>= variant? "AgeEvidence" with
  | ("Unavailable", []) => return none
  | ("Held", [value]) =>
    let held ← record? "IndependentAgeFraction" (observationKeys ++ ["young_fraction"]) value
    return some (← observation held, ← bandAt quantityAt held "young_fraction" "FractionBand" "1")
  | _ => none

private def validBand (band : Band) : Prop := 0 ≤ band.1 ∧ band.1 ≤ band.2
private instance (band : Band) : Decidable (validBand band) := by unfold validBand; infer_instance

private def validFraction (band : Band) : Prop := validBand band ∧ band.2 ≤ 1
private instance (band : Band) : Decidable (validFraction band) := by unfold validFraction; infer_instance

private def trackFor : String → String
  | "Wet" => "DeclaredNormal"
  | "Dry" => "DeclaredDrought"
  | _ => "DeclaredIntervention"

private def issued (target : Target) (inputs : TracerInputs) (outletRelease role : String)
    (discharge : ℚ) (claim : Issue) : Bool :=
  claim.target == target && claim.role == role && claim.release != "" && claim.outletRelease == outletRelease &&
  claim.lineage != "" && claim.original && claim.published == target.window.issue &&
  decide (inputs.available ≤ claim.published ∧ claim.latest ≤ claim.published) &&
  (role == "TracerFree" || decide (inputs.available ≤ claim.latest)) &&
  claim.water == discharge && decide (validFraction claim.youngFraction)

private def observed (target : Target) (fitLineages : List String) (readout : Observation) : Bool :=
  readout.target == target && readout.method != "" && decide (target.window.finish ≤ readout.custody) &&
  readout.lineage != "" && !fitLineages.contains readout.lineage

private def tracerBand : TracerEvidence → Option Band
  | .screened band => some band
  | .detectionLimited limit => some (0, limit)
  | .unavailable => none

private def validTracer : TracerEvidence → Bool
  | .screened band => decide (validBand band)
  | .detectionLimited limit => decide (0 < limit)
  | .unavailable => true

structure Comparison where
  young : Band
  old : Band
  meanAge : Band
  concentration : Band
  mass : Band
  held : Option Band
  deriving DecidableEq, Repr

private def mix (old young fraction : ℚ) : ℚ := old + (young - old) * fraction

def meanAgeSupport (old young fraction : Band) : Band :=
  (mix old.1 young.1 fraction.2, mix old.2 young.2 fraction.1)

private theorem blend_decreases {old young first last : ℝ} (ageOrder : young ≤ old)
    (fractionOrder : first ≤ last) : blend old young last ≤ blend old young first := by
  exact add_le_add_left (mul_le_mul_of_nonpos_left fractionOrder (sub_nonpos.mpr ageOrder)) _

/-- Each physically admitted age pair has its mean in the reported interval
using the very same young fraction as the tracer and water balance. -/
theorem meanAgeSupport_encloses (old young fraction : Band) (older younger share : ℝ)
    (olderIn : older ∈ realBand old) (youngerIn : younger ∈ realBand young)
    (shareIn : share ∈ realBand fraction) (nonnegative : 0 ≤ share) (atMostOne : share ≤ 1)
    (youngBeforeOld : young.2 ≤ old.1) : blend older younger share ∈ realBand (meanAgeSupport old young fraction) := by
  have leftOrder : (young.1 : ℝ) ≤ old.1 :=
    (youngerIn.1.trans youngerIn.2).trans (by exact_mod_cast youngBeforeOld)
  have rightOrder : (young.2 : ℝ) ≤ old.2 :=
    (by exact_mod_cast youngBeforeOld : (young.2 : ℝ) ≤ old.1).trans (olderIn.1.trans olderIn.2)
  have lower := (blend_decreases leftOrder shareIn.2).trans
    (blend_monotone olderIn.1 youngerIn.1 nonnegative atMostOne)
  have upper := (blend_monotone olderIn.2 youngerIn.2 nonnegative atMostOne).trans
    (blend_decreases rightOrder shareIn.1)
  simpa only [realBand, Set.mem_Icc, meanAgeSupport, mix, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, blend]
    using And.intro lower upper

private def compareIssue (target : Target) (inputs : TracerInputs) (claim : Issue)
    (tracer age : Option Band) : Comparison :=
  let f := claim.youngFraction
  let lo := min (mix inputs.old.1 inputs.young.1 f.1) (mix inputs.old.1 inputs.young.1 f.2)
  let hi := max (mix inputs.old.2 inputs.young.2 f.1) (mix inputs.old.2 inputs.young.2 f.2)
  ⟨f, (1 - f.2, 1 - f.1),
    meanAgeSupport target.old.ages target.young.ages f,
    (lo, hi), (claim.water * lo, claim.water * hi), heldSupport f inputs.old inputs.young tracer age⟩

inductive Outcome where
  | compared (discharge : ℚ) (state : String) (young old : AgeBin)
      (pathway baseline : Comparison) (discrimination : String)
  | primaryOutletUnavailable | invalidSelection | unmatchedIssue | reused | unqualified
  deriving DecidableEq, Repr

def assess (original : Value) : Option Outcome := do
  let rows ← Fields.object? ["water.selected", "water.filed", "water.withheld", "tracer_target", "tracer_inputs",
    "pathway", "tracer_free", "held_tracer", "held_age"] original
  let selected ← Fields.field? rows "water.selected"
  let filedRaw ← Fields.field? rows "water.filed"
  let heldRaw ← Fields.field? rows "water.withheld"
  let base ← CatchmentBudgetOriginals.assess (.object [("selected", selected), ("filed", filedRaw), ("withheld", heldRaw)])
  let .assessed _ (.compared _ (.compared discharge _ _ _ _ within)) := base | return .primaryOutletUnavailable
  let filed ← record? "FiledWaterBudget" filedKeys filedRaw
  let outlet ← windowAt filed "target"
  let release ← stringAt filed "release_id"
  let outletLineage ← stringAt filed "fit_lineage"
  let target ← targetAt rows "tracer_target"
  let inputs ← tracerInputs rows
  let pathway ← issueAt rows "pathway"
  let baseline ← issueAt rows "tracer_free"
  let valid := target.window == outlet && inputs.target == target && target.campaign != "" &&
    target.tracer != "" && target.basis != "" && inputs.lineage != "" && target.window.track == trackFor target.state &&
    target.young.path != "" && target.old.path != "" && target.young.path != target.old.path &&
    decide (validBand target.young.ages ∧ validBand target.old.ages ∧ target.young.ages.2 < target.old.ages.1 ∧
      validBand inputs.young ∧ validBand inputs.old)
  if !valid then return .invalidSelection
  if !(decide (0 < discharge) && within && pathway.release != baseline.release &&
    issued target inputs release "PathwayModel" discharge pathway &&
    issued target inputs release "TracerFree" discharge baseline) then return .unmatchedIssue
  let catchment ← outlet.identifiers.head?
  if pathway.campaigns.contains target.campaign || !baseline.campaigns.isEmpty ||
      pathway.catchments.contains catchment || baseline.catchments.contains catchment then return .reused
  let (tracer, evidence) ← heldTracer rows
  let age ← heldAge rows
  let fitLineages := [inputs.lineage, pathway.lineage, baseline.lineage, outletLineage]
  let validAge := (age.map fun (readout, fraction) =>
    observed target fitLineages readout && readout.method != tracer.method && readout.lineage != tracer.lineage &&
      decide (validFraction fraction)).getD true
  if !(observed target fitLineages tracer && validTracer evidence && validAge) then return .unqualified
  let tracerSupport := tracerBand evidence
  let ageSupport := age.map Prod.snd
  let first := compareIssue target inputs pathway tracerSupport ageSupport
  let second := compareIssue target inputs baseline tracerSupport ageSupport
  let decision :=
    if tracerSupport.isNone && ageSupport.isNone then "NoIndependentConstraint"
    else match first.held.isSome, second.held.isSome with
      | true, true => "BothRemain"
      | true, false => "PathwayOnly"
      | false, true => "TracerFreeOnly"
      | false, false => "NeitherFits"
  return .compared discharge target.state target.young target.old first second decision

private def outputQuantity (rows : Object) (key unit : String) : Option ℚ := do
  let dimension : List Int := match unit with
    | "m^3" => [3, 0, 0, 0, 0, 0, 0]
    | "s" => [0, 0, 1, 0, 0, 0, 0]
    | "kg/m^3" => [-3, 1, 0, 0, 0, 0, 0]
    | "kg" => [0, 1, 0, 0, 0, 0, 0]
    | _ => [0, 0, 0, 0, 0, 0, 0]
  let value ← Fields.field? rows key >>= Fields.object? ["kind", "value", "dimension"]
  Fields.field? value "kind" >>= Fields.literal? "quantity"
  let axes ← Fields.field? value "dimension" >>= Fields.array? (fun
    | .integer exponent => some exponent
    | _ => none)
  guard (axes = dimension)
  Fields.field? value "value" >>= Fields.rational? 192

private def outputComparison (rows : Object) (key : String) : Option Comparison := do
  let value ← recordAt rows key "TransitComparison" ["filed_young_fraction", "filed_old_fraction", "mean_age_support",
    "concentration_support", "tracer_mass_support", "jointly_held_young_fraction"]
  let held ← Fields.field? value "jointly_held_young_fraction" >>= variant? "MixtureSupport"
  let support ← match held with
    | ("Feasible", [fraction]) => some <$> band? outputQuantity "FractionBand" "1" fraction
    | ("Empty", []) => some none
    | _ => none
  return ⟨← bandAt outputQuantity value "filed_young_fraction" "FractionBand" "1",
    ← bandAt outputQuantity value "filed_old_fraction" "FractionBand" "1",
    ← bandAt outputQuantity value "mean_age_support" "AgeBand" "s",
    ← bandAt outputQuantity value "concentration_support" "ConcentrationBand" "kg/m^3",
    ← bandAt outputQuantity value "tracer_mass_support" "TracerMassBand" "kg", support⟩

def expectedOutcome (value : Value) : Option Outcome := do
  match ← variant? "TransitOutcome" value with
  | ("PrimaryOutletUnavailable", []) => return .primaryOutletUnavailable
  | ("InvalidSelection", []) => return .invalidSelection
  | ("UnmatchedIssue", []) => return .unmatchedIssue
  | ("HeldGroupReused", []) => return .reused
  | ("UnqualifiedReference", []) => return .unqualified
  | ("Compared", [report]) =>
    let rows ← record? "TransitReport" ["discharge", "state_at_issue", "young", "old", "pathway", "tracer_free",
      "discrimination"] report
    return .compared (← outputQuantity rows "discharge" "m^3")
      (← enumAt rows "state_at_issue" "HydrologicState" stateNames)
      (← ageBinAt outputQuantity rows "young") (← ageBinAt outputQuantity rows "old")
      (← outputComparison rows "pathway") (← outputComparison rows "tracer_free")
      (← enumAt rows "discrimination" "Discrimination"
        ["NoIndependentConstraint", "BothRemain", "PathwayOnly", "TracerFreeOnly", "NeitherFits"])
  | _ => none

def agrees (original expected : Value) : Bool :=
  match assess original, expectedOutcome expected with
  | some actual, some selected => decide (actual = selected)
  | _, _ => false

#print axioms heldSupport_exact
#print axioms tracerRealization_iff
#print axioms heldSupport_realization_iff
#print axioms heldSupport_conservativeRealization
#print axioms meanAgeSupport_encloses

end GeoLean.Language.V1.CatchmentTransitOriginals

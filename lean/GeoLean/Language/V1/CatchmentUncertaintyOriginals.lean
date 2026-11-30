import GeoLean.Language.V1.CatchmentBudgetOriginals
import GeoLean.Validation.SharedSystematicConsistency

/-! Exact finite uncertainty and sensor-holdout arithmetic for GC038/EC031.
The support represents one shared calibration mode and separate local errors.
The original signed residual is retained independently of the resulting enclosure. -/
namespace GeoLean.Language.V1.CatchmentUncertaintyOriginals

open GeoLean.Wire GeoLean.Language.V1.CatchmentBudgetOriginals
open GeoLean.Validation.SharedSystematicConsistency (Band Reading realBand)

private def intersect (left right : Band) : Band :=
  (max left.1 right.1, min left.2 right.2)

private theorem mem_intersect (left right : Band) (mode : ℝ) :
    mode ∈ realBand (intersect left right) ↔ mode ∈ realBand left ∧ mode ∈ realBand right := by
  simp only [realBand, intersect, Set.mem_Icc, Rat.cast_max, Rat.cast_min, max_le_iff, le_min_iff]
  tauto

private def restrict (support : Band) (reading : Reading) (loading : ℚ) : Band :=
  let allowed := reading.permitted
  if 0 < loading then intersect support (allowed.1 / loading, allowed.2 / loading)
  else if loading < 0 then intersect support (allowed.2 / loading, allowed.1 / loading)
  else if allowed.1 ≤ 0 ∧ 0 ≤ allowed.2 then support else (1, 0)

private theorem restrict_exact (reading : Reading) (valid : reading.Valid) (support : Band)
    (loading : ℚ) (mode : ℝ) :
    mode ∈ realBand (restrict support reading loading) ↔
      mode ∈ realBand support ∧ reading.Supports ((loading : ℝ) * mode) := by
  rw [← Reading.permitted_iff valid]
  by_cases positive : 0 < loading
  · have sign : (0 : ℝ) < loading := by exact_mod_cast positive
    simp only [restrict, if_pos positive]
    rw [mem_intersect]
    simp only [realBand, Set.mem_Icc,
      Rat.cast_div, div_le_iff₀ sign, le_div_iff₀ sign, mul_comm mode (loading : ℝ)]
  · by_cases negative : loading < 0
    · have sign : (loading : ℝ) < 0 := by exact_mod_cast negative
      simp only [restrict, if_neg positive, if_pos negative]
      rw [mem_intersect]
      simp only [realBand, Set.mem_Icc,
        Rat.cast_div, div_le_iff_of_neg' sign, le_div_iff_of_neg sign, mul_comm mode (loading : ℝ)]
      tauto
    · have zero : loading = 0 := le_antisymm (le_of_not_gt positive) (le_of_not_gt negative)
      by_cases fits : reading.permitted.1 ≤ 0 ∧ 0 ≤ reading.permitted.2
      · have lo : (reading.permitted.1 : ℝ) ≤ 0 := by exact_mod_cast fits.1
        have hi : 0 ≤ (reading.permitted.2 : ℝ) := by exact_mod_cast fits.2
        simp [restrict, zero, fits, realBand, lo, hi]
      · have outside : ¬ ((reading.permitted.1 : ℝ) ≤ 0 ∧ 0 ≤ (reading.permitted.2 : ℝ)) := by
          intro held
          exact fits ⟨by exact_mod_cast held.1, by exact_mod_cast held.2⟩
        simp only [restrict, zero, Rat.cast_zero, zero_mul, lt_irrefl, if_false, if_neg fits]
        refine ⟨?_, fun held => (outside held.2).elim⟩
        intro empty
        have low : (1 : ℝ) ≤ mode := by simpa [realBand] using empty.1
        have high : mode ≤ (0 : ℝ) := by simpa [realBand] using empty.2
        exact ((by norm_num : ¬ (1 : ℝ) ≤ 0) (low.trans high)).elim

def sharedSupport (support : Band) (storage flow : Reading) (storageLoading flowLoading : ℚ) : Option Band :=
  let allowed := restrict (restrict support storage storageLoading) flow flowLoading
  if allowed.1 ≤ allowed.2 then some allowed else none

/-- The same mode must admit both held readings, each with its own local error. -/
theorem sharedSupport_exact (support : Band) (storage flow : Reading)
    (storageValid : storage.Valid) (flowValid : flow.Valid) (storageLoading flowLoading : ℚ) (mode : ℝ) :
    (match sharedSupport support storage flow storageLoading flowLoading with
    | none => False
    | some allowed => mode ∈ realBand allowed) ↔
      mode ∈ realBand support ∧ storage.Supports ((storageLoading : ℝ) * mode) ∧
        flow.Supports ((flowLoading : ℝ) * mode) := by
  let allowed := restrict (restrict support storage storageLoading) flow flowLoading
  have exactCut : mode ∈ realBand allowed ↔
      mode ∈ realBand support ∧ storage.Supports ((storageLoading : ℝ) * mode) ∧
        flow.Supports ((flowLoading : ℝ) * mode) := by
    dsimp [allowed]
    rw [restrict_exact flow flowValid, restrict_exact storage storageValid]
    tauto
  change (match (if allowed.1 ≤ allowed.2 then some allowed else none) with
    | none => False | some band => mode ∈ realBand band) ↔ _
  by_cases nonempty : allowed.1 ≤ allowed.2
  · simpa only [if_pos nonempty] using exactCut
  · rw [if_neg nonempty, ← exactCut]
    exact ⟨False.elim, fun inside => nonempty (by exact_mod_cast inside.1.trans inside.2)⟩

private structure AffineError where
  loading : ℚ
  localErrors : Band

private def bandAt (rows : Object) (key shape unit : String) : Option Band := do
  let band ← recordAt rows key shape ["lower", "upper"]
  return (← quantityAt band "lower" unit, ← quantityAt band "upper" unit)

private def errorAt (rows : Object) (key : String) : Option AffineError := do
  let error ← recordAt rows key "AffineError" ["shared_loading", "local"]
  return ⟨← quantityAt error "shared_loading" "m^3", ← bandAt error "local" "VolumeBand" "m^3"⟩

private def enumAt (rows : Object) (key name : String) (cases : List String) : Option String := do
  let (branch, []) ← Fields.field? rows key >>= variant? name | none
  guard (branch ∈ cases)
  return branch

private def stringsAt (rows : Object) (key : String) : Option (List String) :=
  Fields.field? rows key >>= Fields.array? string?

private def ordered (left right : ℚ) : Band := (min left right, max left right)

private def addError (left right : AffineError) : AffineError :=
  ⟨left.loading + right.loading, (left.localErrors.1 + right.localErrors.1, left.localErrors.2 + right.localErrors.2)⟩

private def signedError (sign : ℚ) (error : AffineError) : AffineError :=
  ⟨sign * error.loading, ordered (sign * error.localErrors.1) (sign * error.localErrors.2)⟩

private def envelope (mode : Band) (nominal : ℚ) (error : AffineError) : Band :=
  let shared := ordered (error.loading * mode.1) (error.loading * mode.2)
  (nominal + shared.1 + error.localErrors.1, nominal + shared.2 + error.localErrors.2)

inductive HeldDecision where
  | independent (support : Option Band)
  | additionalTotal (support : Option Band)
  | storageMismatch
  | incomplete
  deriving DecidableEq, Repr

private def heldDecision (mode : Band) (closing discharge : AffineError) (definition reference : String) :
    Held → HeldDecision
  | observed =>
    let sameStorage :=
      match reference with
      | "IndependentTotal" | "GravityFootprint" => definition == "TotalCatchment"
      | "IndependentGroundwater" => definition == "Groundwater"
      | "IndependentReservoir" => definition == "Surface"
      | _ => false
    if !sameStorage then .storageMismatch else
      match observed with
      | .compared (.compared storage a b _ _ _) (.compared flow c d _ _ _) =>
        let support := sharedSupport mode ⟨storage, (a, b), closing.localErrors⟩ ⟨flow, (c, d), discharge.localErrors⟩
          closing.loading discharge.loading
        if reference = "GravityFootprint" then .additionalTotal support else .independent support
      | _ => .incomplete

inductive Outcome where
  | compared (original loading : ℚ) (localErrors enclosure : Band) (zeroCompatible : Bool) (held : HeldDecision)
  | unavailable
  | unmatched
  | reused
  | nonphysical
  deriving DecidableEq, Repr

private def updateTerms (filed errors : Object) : Option (List (ℚ × ℚ × Bool × AffineError)) := do
  let opening ← quantityAt filed "opening_storage" "m^3"
  let closing ← quantityAt filed "closing_storage" "m^3"
  let openingError ← errorAt errors "opening"
  let closingError ← errorAt errors "closing"
  let fluxes ← recordAt filed "fluxes" "FluxRecord" (fluxRoles.map Prod.fst)
  let flows ← fluxRoles.mapM fun (role, sign) => do
    let some amount ← Fields.field? fluxes role >>= volume? | none
    let boundary := role == "net_boundary_inflow"
    let error ← errorAt errors (if boundary then "boundary" else role)
    return (amount, sign, !boundary, error)
  return [(opening, 1, true, openingError), (closing, -1, true, closingError)] ++ flows

/-- Keep issue identity, calibration timing and held-group independence tied to
the same original inputs from which the residual and support are computed. -/
def assess (original : Value) : Option Outcome := do
  let inputs ← Fields.object? ["water.selected", "water.filed", "water.withheld", "uncertainty_plan", "sensor_holdout"] original
  let selected ← Fields.field? inputs "water.selected"
  let filedRaw ← Fields.field? inputs "water.filed"
  let heldRaw ← Fields.field? inputs "water.withheld"
  let base ← CatchmentBudgetOriginals.assess (.object [("selected", selected), ("filed", filedRaw), ("withheld", heldRaw)])
  let .assessed (.unadjusted _ nominal _) observations := base | return .unavailable
  let filed ← record? "FiledWaterBudget" filedKeys filedRaw
  let held ← record? "HeldCatchment" heldKeys heldRaw
  let target ← windowAt filed "target"
  let release ← stringAt filed "release_id"
  let lineage ← stringAt filed "fit_lineage"
  let latest ← quantityAt filed "latest_input_at" "s"
  let plan ← recordAt inputs "uncertainty_plan" "UncertaintyPlan"
    ["target", "release_id", "shared_mode_id", "frozen_at", "mode", "errors"]
  let holdout ← recordAt inputs "sensor_holdout" "SensorHoldout"
    ["target", "release_id", "fit_lineage", "fitted_catchments", "fitted_sensor_classes", "storage_class_id",
      "outlet_class_id", "storage_definition", "storage_reference"]
  let planWindow ← windowAt plan "target"
  let holdoutWindow ← windowAt holdout "target"
  let planRelease ← stringAt plan "release_id"
  let heldRelease ← stringAt holdout "release_id"
  let heldLineage ← stringAt holdout "fit_lineage"
  let shared ← stringAt plan "shared_mode_id"
  let frozen ← quantityAt plan "frozen_at" "s"
  let storageClass ← stringAt holdout "storage_class_id"
  let outletClass ← stringAt holdout "outlet_class_id"
  let sourceStorage ← recordAt held "closing_storage" "HeldReadout" readoutKeys >>= (stringAt · "measurement_class_id")
  let sourceOutlet ← recordAt held "discharge" "HeldReadout" readoutKeys >>= (stringAt · "measurement_class_id")
  if planWindow ≠ target || holdoutWindow ≠ target || planRelease ≠ release || heldRelease ≠ release ||
      heldLineage ≠ lineage || shared = "" || latest < frozen || storageClass ≠ sourceStorage ||
      outletClass ≠ sourceOutlet || storageClass = outletClass then return .unmatched
  let fitted ← stringsAt holdout "fitted_catchments"
  let classes ← stringsAt holdout "fitted_sensor_classes"
  let some catchment := target.identifiers.head? | none
  if fitted.contains catchment || classes.contains storageClass || classes.contains outletClass then return .reused
  let mode ← bandAt plan "mode" "ModeBand" "1"
  let errors ← recordAt plan "errors" "CalibrationErrors"
    ["opening", "closing", "precipitation", "evapotranspiration", "discharge", "withdrawals", "boundary"]
  let terms ← updateTerms filed errors
  if 0 < mode.1 || mode.2 < 0 || terms.any (fun (value, _, physical, error) =>
      0 < error.localErrors.1 || error.localErrors.2 < 0 || (physical && (envelope mode value error).1 < 0)) then
    return .nonphysical
  let total := terms.foldl (fun current (_, sign, _, error) => addError current (signedError sign error)) ⟨0, (0, 0)⟩
  let enclosure := envelope mode nominal total
  let closing ← errorAt errors "closing"
  let discharge ← errorAt errors "discharge"
  let definition ← enumAt holdout "storage_definition" "StorageDefinition" ["TotalCatchment", "Groundwater", "Surface"]
  let reference ← enumAt holdout "storage_reference" "StorageReference"
    ["IndependentTotal", "GravityFootprint", "IndependentGroundwater", "IndependentReservoir"]
  return .compared nominal total.loading total.localErrors enclosure (decide (enclosure.1 ≤ 0 ∧ 0 ≤ enclosure.2))
    (heldDecision mode closing discharge definition reference observations)

private def dimensionedAt (rows : Object) (key : String) (volume : Bool) : Option ℚ := do
  let quantity ← Fields.field? rows key >>= Fields.object? ["kind", "value", "dimension"]
  Fields.field? quantity "kind" >>= Fields.literal? "quantity"
  let dimension ← Fields.field? quantity "dimension" >>= Fields.array? (Fields.natural? 3)
  guard (dimension = (if volume then 3 else 0) :: List.replicate 6 0)
  Fields.field? quantity "value" >>= Fields.rational? 192

private def outputBand? (shape : String) (volume : Bool) (value : Value) : Option Band := do
  let rows ← record? shape ["lower", "upper"] value
  return (← dimensionedAt rows "lower" volume, ← dimensionedAt rows "upper" volume)

private def outputSupport? (value : Value) : Option (Option Band) := do
  match ← variant? "SharedSupport" value with
  | ("Empty", []) => return none
  | ("Compatible", [band]) => return some (← outputBand? "ModeBand" false band)
  | _ => none

private def outputHeld? (value : Value) : Option HeldDecision := do
  match ← variant? "HeldPairOutcome" value with
  | ("IndependentComparison", [support]) => return .independent (← outputSupport? support)
  | ("AdditionalTotalStorageConstraint", [support]) => return .additionalTotal (← outputSupport? support)
  | ("StorageDefinitionMismatch", []) => return .storageMismatch
  | ("IncompleteHeldSupport", []) => return .incomplete
  | _ => none

/-- Decode the exact typed result selected by the registered reference, including units. -/
def expectedOutcome (value : Value) : Option Outcome := do
  match ← variant? "UncertaintyOutcome" value with
  | ("RawBudgetUnavailable", []) => return .unavailable
  | ("UnmatchedPlanOrHoldout", []) => return .unmatched
  | ("ReusedHeldGroup", []) => return .reused
  | ("NonphysicalEnclosure", []) => return .nonphysical
  | ("Compared", [value]) =>
    let rows ← record? "UncertaintyComparison" ["residual", "joint_held"] value
    let residual ← recordAt rows "residual" "SignedResidual"
      ["original", "common_loading", "local_error", "enclosure", "zero_compatible"]
    let zero ← Fields.field? residual "zero_compatible" >>= Fields.object? ["kind", "value"]
    Fields.field? zero "kind" >>= Fields.literal? "bool"
    let .bool compatible ← Fields.field? zero "value" | none
    return .compared (← dimensionedAt residual "original" true) (← dimensionedAt residual "common_loading" true)
      (← Fields.field? residual "local_error" >>= outputBand? "VolumeBand" true)
      (← Fields.field? residual "enclosure" >>= outputBand? "VolumeBand" true) compatible
      (← Fields.field? rows "joint_held" >>= outputHeld?)
  | _ => none

def agrees (original expected : Value) : Bool :=
  match assess original, expectedOutcome expected with
  | some actual, some selected => decide (actual = selected)
  | _, _ => false

#print axioms sharedSupport_exact

end GeoLean.Language.V1.CatchmentUncertaintyOriginals
